import Std.Data.TreeMap
import Std.Data.TreeSet
import Omegyu.Evm.Asm
import Omegyu.Ir.Free

/-!
# From intermediate code to assembly

The stack is modelled while code is emitted: which variable each word of
it holds.  A variable is read by a `DUP` of its depth, or, when this is its
last use and nothing of the step under way lies above it, taken where it
is.  Which uses are last is known from the variables alive after each step
(`Live`), computed once from the leaves up.

Code never falls through, so nothing is popped when a variable dies: what
lies under the top of the stack at an end is of no consequence.  Only a
jump to a join point or to the head of a loop restores a layout, the one
the stack had where the join point or the loop was declared, with the
arguments on top.

`DUP` reaches sixteen words.  A variable some use of which is deeper is
recorded in `far`, and the code is emitted again with it kept off the
stack: read again from the call data when it is a word of it, else kept in
a cell of memory after everything used as scratch.

A variable bound to a small constant or a fact of the call has no home:
each use computes it.

A repeated wide literal can stay on the stack between operations, even
across a branch. When the extra words would force a spill, emission
retries without them. The ordinary symbolic checker validates all moves.

A procedure's body is emitted once, after the code, when something invokes
it.  An invocation pushes the arguments, the last on top, then `call`
pushes where to return and jumps.  The body starts with that address on
top of its parameters and keeps it as a variable; a yield leaves it on top
of the results, the last result under it, pops every other word of the
body's, and `leave` jumps back.  The address is a label, which never goes
to a cell: a yield that would find it beyond `DUP`'s reach first pops the
words no result reads, and emission fails if it is still beyond.  So the
callee pops its arguments and the address, and the caller finds the results where the arguments were, with
its own words under them untouched.  The cells of a body's variables lie
past those of all code emitted before it, so an invocation overwrites no
cell its invoker reads after it.
-/

namespace Omegyu.Compile.Emit

open Omegyu.Evm

def callOp : Ir.CallKind → Op
  | .ordinary => .call
  | .static => .staticcall
  | .delegate => .delegatecall

def createOp (salt : Option Ir.Expr) : Op := if salt.isSome then .create2 else .create

abbrev VarSet := Std.TreeSet Ir.Var

/-- Liveness and repeated literal operands travel up the same tree.
A word can be reused on either successor of a branch. -/
structure Uses where
  vars : VarSet := {}
  wide : Std.TreeSet U256 := {}
  deriving Inhabited

namespace Uses

def union (a b : Uses) : Uses :=
  let merge {α : Type} [Ord α] (x y : Std.TreeSet α) :=
    if x.size ≤ y.size then x.foldl (·.insert ·) y else y.foldl (·.insert ·) x
  ⟨merge a.vars b.vars, merge a.wide b.wide⟩

def insert (s : Uses) (v : Ir.Var) : Uses := { s with vars := s.vars.insert v }

def contains (s : Uses) (v : Ir.Var) : Bool := s.vars.contains v

/-- Leave short constants and masks to the literal compressor. -/
def worthKeeping (w : U256) : Bool :=
  w.toNat ≥ 2^96 && (~~~w).toNat ≥ 2^96 && w.toNat &&& (w.toNat + 1) != 0

def uses (e : Ir.Expr) (into : Uses := {}) : Uses :=
  match e with
  | .lit w => if worthKeeping w then { into with wide := into.wide.insert w } else into
  | _ => e.free.foldl (·.insert ·) into

def usesAll (es : List Ir.Expr) (into : Uses := {}) : Uses :=
  es.foldl (fun s e => uses e s) into

def without (s : Uses) (vs : List Ir.Var) : Uses :=
  { s with vars := vs.foldl (·.erase ·) s.vars }

end Uses

/-- The variables alive before each node of code, in the code's shape. -/
inductive Live where
  | leaf (live : Uses)
  | step (live : Uses) (rest : Live)
  | fork (live : Uses) (first second : Live)
  deriving Inhabited

def Live.live : Live → Uses
  | leaf l | step l _ | fork l _ _ => l

open Uses in
/-- The variables alive before each node: those a path from it reads
before binding.  A jump reads what its join point's body does, the end of
a turn what the loop does, and a yield `back` besides its results: the
variable that holds where the procedure returns. -/
def alive (joins : List (Ir.Join × Uses)) (next back : Uses) : Ir.Code → Live
  | .let_ v e rest => bind [e] [v] (alive joins next back rest)
  | .sload v _ key rest => bind [key] [v] (alive joins next back rest)
  | .sstore _ key value rest => bind [key, value] [] (alive joins next back rest)
  | .mload v offset rest => bind [offset] [v] (alive joins next back rest)
  | .mstore offset value rest | .mstore8 offset value rest =>
    bind [offset, value] [] (alive joins next back rest)
  | .mcopy target source size rest | .calldatacopy target source size rest
  | .codecopy target source size rest | .returndatacopy target source size rest =>
    bind [target, source, size] [] (alive joins next back rest)
  | .returndatasize v rest => bind [] [v] (alive joins next back rest)
  | .alloc v size rest => bind [size] [v] (alive joins next back rest)
  | .keccak v offset size rest => bind [offset, size] [v] (alive joins next back rest)
  | .log topics offset size rest => bind (offset :: size :: topics) [] (alive joins next back rest)
  | .call ok _ target value offset size out outSize rest =>
    bind [target, value, offset, size, out, outSize] [ok] (alive joins next back rest)
  | .create v value offset size salt rest =>
    bind (value :: offset :: size :: salt.toList) [v] (alive joins next back rest)
  | .extcodesize v account rest | .balance v account rest =>
    bind [account] [v] (alive joins next back rest)
  | .branch condition nonzero zero =>
    let a := alive joins next back nonzero
    let b := alive joins next back zero
    .fork (uses condition (union a.live b.live)) a b
  | .join j params body scope =>
    let b := alive joins next back body
    let s := alive ((j, b.live.without params) :: joins) next back scope
    .fork s.live b s
  | .jump j args => .leaf (usesAll args ((joins.lookup j).getD {}))
  | .loop count index state init body after =>
    let a := alive joins next back after
    -- What a later turn or the code after the loop reads is alive
    -- throughout the body.
    let around :=
      union (a.live.without state)
        ((body.free.foldl (·.insert ·) ({} : Uses)).without (index :: state))
    -- The end of a turn reads the index, to step it.
    let b := alive joins (around.insert index) back body
    .fork (usesAll (count :: init) around) b a
  | .continue_ state => .leaf (usesAll state next)
  -- A procedure's body is emitted apart, with its own variables.
  | .proc _ _ _ scope =>
    let s := alive joins next back scope
    .step s.live s
  | .invoke _ args results rest => bind args results (alive joins next back rest)
  | .yield results => .leaf (usesAll results back)
  | .ret offset size | .revert offset size => .leaf (usesAll [offset, size])
  | .stop | .panic _ | .limit .. | .bubble | .deploy => .leaf {}
where
  bind (reads : List Ir.Expr) (binds : List Ir.Var) (rest : Live) : Live :=
    .step (Uses.usesAll reads (rest.live.without binds)) rest

/-- Where a variable that is not on the stack is. -/
inductive Home where
  /-- Nowhere: each use computes the expression, which reads no variable. -/
  | again (e : Ir.Expr)
  /-- In memory, at an offset. -/
  | cell (offset : Nat)

/-- A join point or the head of a loop: its label, the height of the stack
under its parameters, and how many they are. -/
structure Landing where
  label : Label
  base : Nat
  params : Nat

/-- A procedure in scope: the label of its entry and how many words it
takes. -/
structure Callee where
  entry : Label
  params : Nat

/-- A procedure's body to emit once its procedure is invoked: its entry,
parameters, code and the procedures in scope where it was declared. -/
structure Body where
  entry : Label
  params : List Ir.Var
  code : Ir.Code
  procs : List (Ir.Proc × Callee)

/-- What the emitter can reuse at this position on the stack. -/
inductive Resident where
  | temp
  | named (v : Ir.Var)
  | literal (w : U256)
  deriving BEq, Inhabited

def Resident.name? : Resident → Option Ir.Var
  | .named v => some v
  | _ => none

/-- What depends on the path code is emitted along. -/
structure Path where
  /-- Known stack contents, top first. -/
  stack : List Resident := []
  homes : Std.TreeMap Ir.Var Home := {}
  /-- The words from the bottom that a join point or a loop needs where
  they are. -/
  floor : Nat := 0
  /-- The cells of memory that hold a variable. -/
  cells : List (Nat × Ir.Var) := []
  joins : List (Ir.Join × Landing) := []
  /-- The innermost loop: its head and its index. -/
  loop : Option (Landing × Ir.Var) := none
  /-- Whether no path to here has allocated memory. -/
  unallocated : Bool := true
  procs : List (Ir.Proc × Callee) := []
  /-- In a procedure's body, the variable that holds where it returns and
  how many results it yields. -/
  ret : Option (Ir.Var × Nat) := none
  /-- The first cell the code may give a variable: a procedure's cells lie
  past those of the code emitted before it, so that none of them holds a
  value an invoker keeps across the invocation. -/
  cellBase : Nat := 0

/-- The path with what a variable named hidden: a name bound again shadows
its earlier binding, whose word stays on the stack unnamed. -/
def Path.hide (p : Path) (v : Ir.Var) : Path :=
  { p with
    stack := p.stack.map fun e => if e == .named v then .temp else e
    homes := p.homes.erase v
    cells := p.cells.filter (·.2 != v) }

/-- The path with what some variables named hidden. -/
def Path.hideAll (p : Path) (vs : List Ir.Var) : Path := vs.foldl Path.hide p

/-- The state of emission. -/
structure Emitter where
  code : Array Instr := #[]
  retain : Bool := true
  retained : Bool := false
  nextLabel : Label := 0
  path : Path := {}
  /-- The words of the step under way above the variables. -/
  temps : Nat := 0
  /-- The uses of each variable left in the step under way. -/
  pending : List (Ir.Var × Nat) := []
  /-- The shared exits code jumps to, made on first use. -/
  revertEmpty : Option Label := none
  panics : List (Nat × Label) := []
  bubble : Option Label := none
  /-- The variables to keep off the stack, which an earlier pass found. -/
  off : VarSet := {}
  /-- The variables used deeper than `DUP` reaches, which this pass found. -/
  far : VarSet := {}
  /-- Whether this pass found where a procedure returns deeper than `DUP`
  reaches: a label, which never goes to memory. -/
  lost : Bool := false
  /-- Where the cells of variables kept in memory start. -/
  frame : Nat := 0x40
  /-- The cells given out at once, at most. -/
  cells : Nat := 0
  /-- A number for a variable the emitter makes. -/
  hidden : Ir.Var := 0
  /-- The size of the runtime code, which creation code appends to itself. -/
  runtimeSize : Nat := 0
  /-- Where allocated memory starts: after the cells, as an earlier pass
  counted them. -/
  heapBase : Nat := 0
  /-- Whether the code allocates memory. -/
  allocates : Bool := false
  /-- The bodies of the procedures declared, in order. -/
  bodies : Array Body := #[]
  /-- The entry of each procedure invoked, with how many results it yields. -/
  arities : List (Label × Nat) := []
  /-- The entries whose bodies are emitted. -/
  done : List Label := []
  /-- For the entry of each body emitted, its first cell: it and what it
  invokes write none before. -/
  bases : List (Label × Nat) := []
  /-- For the entry of each procedure invoked, whether no path to any of its
  invocations had allocated memory. -/
  entered : List (Label × Bool) := []

abbrev EmitM := StateT Emitter (Except String)

def emit (i : Instr) : EmitM Unit :=
  modify fun g => { g with code := g.code.push i }

def op (o : Op) : EmitM Unit := emit (.op o)

def fresh : EmitM Label :=
  modifyGet fun g => (g.nextLabel, { g with nextLabel := g.nextLabel + 1 })

def push (n : Nat) : EmitM Unit := op (Op.pushWord (BitVec.ofNat 256 n))

/-- `DUPn`, for `n` from 1. -/
def dup (n : Nat) : EmitM Unit :=
  if h : 0 < n ∧ n ≤ 16 then op (.dup ⟨n - 1, by omega⟩)
  else throw s!"a value is {n} words deep, beyond the 16 that DUP reaches"

/-- `SWAPn`, for `n` from 1. -/
def swap (n : Nat) : EmitM Unit :=
  if h : 0 < n ∧ n ≤ 16 then op (.swap ⟨n - 1, by omega⟩)
  else throw s!"a value is {n} words deep, beyond the 16 that SWAP reaches"

def revertEmptyLabel : EmitM Label := do
  match (← get).revertEmpty with
  | some l => return l
  | none =>
    let l ← fresh
    modify fun g => { g with revertEmpty := some l }
    return l

def bubbleLabel : EmitM Label := do
  match (← get).bubble with
  | some l => return l
  | none =>
    let l ← fresh
    modify fun g => { g with bubble := some l }
    return l

def panicLabel (code : Nat) : EmitM Label := do
  match (← get).panics.find? (·.1 == code) with
  | some (_, l) => return l
  | none =>
    let l ← fresh
    modify fun g => { g with panics := (code, l) :: g.panics }
    return l

def jumpIf (l : Label) : EmitM Unit := do
  emit (.pushLabel l)
  op .jumpi

def jump (l : Label) : EmitM Unit := do
  emit (.pushLabel l)
  op .jump

def getPath : EmitM Path := return (← get).path

def setPath (p : Path) : EmitM Unit := modify fun g => { g with path := p }

def modifyPath (f : Path → Path) : EmitM Unit := modify fun g => { g with path := f g.path }

/-- Records a word pushed for the step under way. -/
def pushed : EmitM Unit :=
  modify fun g =>
    { g with temps := g.temps + 1, path := { g.path with stack := .temp :: g.path.stack } }

/-- Records that an instruction took `taken` words and left `left`. -/
def took (taken left : Nat) : EmitM Unit :=
  modify fun g =>
    { g with
      temps := g.temps + left - taken
      path := { g.path with stack := List.replicate left .temp ++ g.path.stack.drop taken } }

/-- Starts a step that reads some expressions. -/
def begin (reads : List Ir.Expr) : EmitM Unit :=
  let counted := (reads.flatMap Ir.Expr.free).foldl
    (fun counts v =>
      match counts.lookup v with
      | some n => (v, n + 1) :: counts.filter (·.1 != v)
      | none => (v, 1) :: counts)
    ([] : List (Ir.Var × Nat))
  modify fun g => { g with temps := 0, pending := counted }

/-- First cell above all homes on this path, including the cells
reserved for the caller of a procedure. -/
def Path.nextCell (p : Path) : Nat :=
  p.cells.foldl (fun n c => max n (c.1 + 1)) p.cellBase

/-- A removal by SWAP and POP rotates the kept words left by one.
Undo all the rotations at once. Each cycle moves its words through
the top of the stack, restoring that top word between cycles. -/
def unrotate (k m : Nat) : EmitM Unit := do
  if m % k = 0 then return
  let cycles := Nat.gcd m k
  for start in [0:cycles] do
    if start ≠ 0 then swap start
    for i in [1:k / cycles] do swap ((start + i * m) % k)
    if start ≠ 0 then swap start

/-- Remove the `m` words beneath the top `k`, preserving their order.
Only the prefix beyond SWAP16 needs temporary cells. -/
def slide (k m : Nat) : EmitM Unit := do
  if m = 0 then return
  if k = 0 then
    for _ in [0:m] do op .pop
    return
  let kept := min k 16
  let saved := k - kept
  let g ← get
  let base := g.path.nextCell
  let slot (i : Nat) := g.frame + 32 * (base + i + 1)
  if saved ≠ 0 then
    modify fun g => { g with cells := max g.cells (base + saved) }
    for i in [0:saved] do
      push (slot i)
      op .mstore
  for _ in [0:m] do
    swap kept
    op .pop
  unrotate kept m
  for i in [0:saved] do
    push (slot (saved - 1 - i))
    op .mload

def envOp : Ir.Env → EmitM Unit
  | .address => op .address
  | .caller => op .caller
  | .origin => op .origin
  | .callvalue => op .callvalue
  | .calldatasize => op .calldatasize
  | .timestamp => op .timestamp
  | .number => op .number
  | .chainid => op .chainid
  | .coinbase => op .coinbase
  | .prevrandao => op .prevrandao
  | .gaslimit => op .gaslimit
  | .basefee => op .basefee
  | .blobbasefee => op .blobbasefee
  | .gasprice => op .gasprice
  | .codesize => op .codesize
  | .codeEnd => do emit (.pushEnd (← get).runtimeSize)

def inputOp : Ir.Input → Op
  | .calldata => .calldataload
  | .blockHash => .blockhash
  | .blobHash => .blobhash

def op1 : Ir.Op1 → Op
  | .iszero => .iszero
  | .not => .not

def op2 : Ir.Op2 → Op
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod | .exp => .exp
  | .sdiv => .sdiv | .smod => .smod | .slt => .slt | .sgt => .sgt | .sar => .sar
  | .signextend => .signextend
  | .lt => .lt | .gt => .gt | .eq => .eq
  | .and => .and | .or => .or | .xor => .xor | .shl => .shl | .shr => .shr | .byte => .byte

def op3 : Ir.Op3 → Op
  | .addmod => .addmod
  | .mulmod => .mulmod

/-- The instruction that computes the same on its operands exchanged. -/
def exchanged : Ir.Op2 → Option Ir.Op2
  | .add => some .add | .mul => some .mul | .eq => some .eq
  | .and => some .and | .or => some .or | .xor => some .xor
  | .lt => some .gt | .gt => some .lt
  | .slt => some .sgt | .sgt => some .slt
  | _ => none

/-- Whether this use of a variable is its last: the step under way reads
it no more and nothing after the step does. -/
def lastUse (live : Uses) (v : Ir.Var) : EmitM Bool := do
  let g ← get
  return (g.pending.lookup v).getD 0 == 0 && !live.contains v

/-- Counts a use of a variable in the step under way. -/
def used (v : Ir.Var) : EmitM Unit :=
  modify fun g =>
    { g with pending := g.pending.map fun (u, n) => if u == v then (u, n - 1) else (u, n) }

/-- The depth of a variable on the stack, from 1. -/
def depthOf (v : Ir.Var) : EmitM (Option Nat) := do
  return ((← get).path.stack.idxOf? (.named v)).map (· + 1)

/-- Pushes a variable, the variables in `live` being read after the step
under way. -/
def readVar (live : Uses) (expr : Ir.Expr → EmitM Unit) (v : Ir.Var) : EmitM Unit := do
  used v
  let g ← get
  match g.path.homes.get? v with
  | some (.again e) => expr e
  | some (.cell offset) =>
    push offset
    op .mload
    pushed
  | none =>
    let some depth ← depthOf v | throw s!"the variable {v} is used out of its scope"
    let height := g.path.stack.length
    let free := height - depth ≥ g.path.floor
    if (← lastUse live v) && g.temps = 0 && free && depth ≤ 17 then
      -- Taken where it is, or exchanged with the top.
      if depth > 1 then
        swap (depth - 1)
        let top := g.path.stack.headD .temp
        modifyPath fun p => { p with stack := (p.stack.set (depth - 1) top).set 0 .temp }
      else modifyPath fun p => { p with stack := p.stack.set 0 .temp }
      modify fun g => { g with temps := 1 }
    else if depth ≤ 16 then
      dup depth
      pushed
    else
      -- Where a procedure returns is a label: it stays on the stack.
      if g.path.ret.any (·.1 == v) then modify fun g => { g with lost := true }
      else modify fun g => { g with far := g.far.insert v }
      op (.push 0 0)
      pushed

/-- The two operands when both are variables last used here that hold the
two top words of the stack: whether the first is on top. -/
def topTwo (live : Uses) (x y : Ir.Expr) : EmitM (Option Bool) := do
  let (.var a, .var b) := (x, y) | return none
  let g ← get
  if a == b || g.temps ≠ 0 || g.path.stack.length < g.path.floor + 2 then return none
  if g.path.homes.contains a || g.path.homes.contains b then return none
  let dead (v : Ir.Var) := (g.pending.lookup v).getD 0 == 1 && !live.contains v
  unless dead a && dead b do return none
  match g.path.stack with
  | .named s :: .named t :: _ =>
    if s == a && t == b then return some true
    else if s == b && t == a then return some false
    else return none
  | _ => return none

/-- Whether to evaluate the left operand first so `readVar` can consume
its stack slot on last use. Only move a deeper word when the operator can
be exchanged and the other operand has no stack variables. -/
def leftFirst (live : Uses) (x other : Ir.Expr) (exchange : Bool) : EmitM Bool := do
  let .var a := x | return false
  let g ← get
  if g.temps ≠ 0 || g.path.homes.contains a || live.contains a then return false
  unless (g.pending.lookup a).getD 0 == 1 && !other.free.contains a do return false
  let some d ← depthOf a | return false
  return g.path.stack.length ≥ g.path.floor + d &&
    (d == 1 || (exchange && d ≤ 17 && other.free.isEmpty))

/-- Takes operands that are distinct variables last used here and already
the top of the stack, the first on top. -/
def takeAll (live : Uses) (xs : List Ir.Expr) : EmitM Bool := do
  let g ← get
  let some vars := xs.mapM (fun | .var v => some v | _ => none) | return false
  if vars.isEmpty || g.temps ≠ 0 || g.path.stack.length < g.path.floor + vars.length then
    return false
  unless vars.eraseDups.length == vars.length do return false
  unless g.path.stack.take vars.length == vars.map Resident.named do return false
  unless vars.all fun v =>
      (g.pending.lookup v).getD 0 == 1 && !live.contains v && !g.path.homes.contains v do
    return false
  for v in vars do used v
  modify fun g =>
    { g with
      temps := vars.length
      path :=
        { g.path with
          stack := List.replicate vars.length .temp ++ g.path.stack.drop vars.length } }
  return true

/-- The last operand is evaluated first. Keep it underneath the
operands when it is a wide literal used again, with no exchange.
Loop state and procedure results have prescribed stack positions. -/
def retainFirst (live : Uses) (xs : List Ir.Expr) : EmitM Unit := do
  let some (.lit w) := xs.getLast? | return
  let g ← get
  unless g.retain && live.wide.contains w && g.path.stack.length < 16 &&
      !g.path.stack.contains (.literal w) do return
  op (Op.pushWord w)
  modify fun g => { g with retained := true, path :=
    { g.path with stack := .literal w :: g.path.stack } }

/-- A retained word has the same cost to copy as a direct nonzero
push. Only the first use has paid for the extra stack entry. -/
def literal (w : U256) : EmitM Unit := do
  if Uses.worthKeeping w then
    if let some k := (← getPath).stack.idxOf? (.literal w) then
      if k < 16 then
        dup (k + 1)
        pushed
        return
  op (Op.pushWord w)
  pushed

/-- Pushes the value of an expression, the variables in `live` being read
after the step under way. -/
def expr (live : Uses) : Ir.Expr → EmitM Unit
  | .lit w => literal w
  | .var v => readVar live (fun e => constant e) v
  | .env e => do
    envOp e
    pushed
  | .input source index => do
    expr live index
    op (inputOp source)
    took 1 1
  | .un o x => do
    expr live x
    op (op1 o)
    took 1 1
  | .bin o x y => do
    -- The end of the code and a literal after it are one push.
    if let (.add, .env .codeEnd, .lit k) := (o, x, y) then
      emit (.pushEnd ((← get).runtimeSize + k.toNat))
      pushed
      return
    match ← topTwo live x y with
    | some inOrder =>
      used (x.free.headD 0)
      used (y.free.headD 0)
      modifyPath fun p => { p with stack := .temp :: .temp :: p.stack.drop 2 }
      modify fun g => { g with temps := 2 }
      if inOrder then op (op2 o)
      else
        match exchanged o with
        | some o => op (op2 o)
        | none => do
          swap 1
          op (op2 o)
      took 2 1
    | none =>
      if ← leftFirst live x y (exchanged o).isSome then
        expr live x
        expr live y
        match exchanged o with
        | some o => op (op2 o)
        | none => do
          swap 1
          op (op2 o)
      else
        expr live y
        expr live x
        op (op2 o)
      took 2 1
  | .tern o x y z => do
    expr live z
    expr live y
    expr live x
    op (op3 o)
    took 3 1
where
  /-- An expression that reads no variable. -/
  constant : Ir.Expr → EmitM Unit
    | .lit w => do
      op (Op.pushWord w)
      pushed
    | .env e => do
      envOp e
      pushed
    | .input .calldata (.lit w) => do
      op (Op.pushWord w)
      op .calldataload
      pushed
    | _ => throw "a variable without a home is not a constant"

/-- Pushes an instruction's operands, the first on top.  Two variables last
used here that hold the two top words the other way round are exchanged,
for the price of the copy that would leave a word behind. -/
def operands (live : Uses) (xs : List Ir.Expr) : EmitM Unit := do
  if ← takeAll live xs then return
  if let [x, y] := xs then
    if ← takeAll live [y, x] then
      swap 1
      return
    if ← leftFirst live x y false then
      expr live x
      expr live y
      swap 1
      return
  for x in xs.reverse do expr live x

/-- A cell of memory that no variable alive holds. -/
def cell (live : Uses) : EmitM Nat := do
  let g ← get
  let held := (g.path.cells.filter fun (_, v) => live.contains v).map (·.1)
  let base := g.path.cellBase
  let index := ((List.range (held.length + 1)).map (· + base)).find? (!held.contains ·)
    |>.getD (base + held.length)
  modify fun g => { g with cells := max g.cells (index + 1) }
  return index

/-- Move a live binding from the top of the stack to an emitter cell. -/
def saveTop (live : Uses) (v : Ir.Var) : EmitM Unit := do
  let g ← get
  let index ← cell live
  -- The first cell holds how much memory is allocated.
  let offset := g.frame + 32 * (index + 1)
  push offset
  op .mstore
  modify fun g =>
    { g with
      temps := 0
      path :=
        { g.path with
          stack := g.path.stack.drop 1
          homes := g.path.homes.insert v (.cell offset)
          cells := (index, v) :: g.path.cells.filter (·.1 != index) } }

/-- Parameters arrive with the last on top. Leave at most `keep` words
above the enclosing stack, saving only the excess that will be read. -/
def keepParams (live : Uses) (params : List Ir.Var) (keep : Nat) :
    EmitM (List Ir.Var) := do
  if params.length ≤ keep then return params
  for v in (params.drop keep).reverse do
    if live.contains v then saveTop live v
    else
      op .pop
      took 1 0
  return params.take keep

/-- Gives the word on top of the stack to a variable that is read after
the step: it stays there, or goes to a cell when the variable is kept off
the stack. -/
def define (live : Uses) (v : Ir.Var) : EmitM Unit := do
  modifyPath (·.hide v)
  let g ← get
  if g.off.contains v && live.contains v then
    saveTop live v
  else
    modify fun g =>
      { g with temps := 0, path := { g.path with stack := g.path.stack.set 0 (.named v) } }

/-- Copies to cells the parameters on the stack that are kept off it. -/
def settle (live : Uses) (params : List Ir.Var) : EmitM Unit := do
  for v in params do
    let g ← get
    if g.off.contains v && live.contains v then
      let some depth ← depthOf v | throw s!"the parameter {v} is not on the stack"
      dup depth
      pushed
      -- The word on the stack is a parameter of the layout: it stays,
      -- unnamed, and the copy is the variable.
      modifyPath fun p => { p with stack := p.stack.set depth .temp }
      define live v

/-- A step: pushes the operands, the first on top, runs an instruction
that takes them, and names what it leaves. -/
def step (live : Uses) (xs : List Ir.Expr) (o : Op) (result : Option Ir.Var := none) :
    EmitM Unit := do
  begin xs
  retainFirst live xs
  operands live xs
  op o
  match result with
  | some v =>
    took xs.length 1
    define live v
  | none =>
    took xs.length 0
    modify fun g => { g with temps := 0 }

/-- The label of the shared exit that code is, if it is one. -/
def exit? : Ir.Code → Option (EmitM Label)
  | .limit .. => some (panicLabel 0x41)
  | .panic code => some (panicLabel code)
  | .bubble => some bubbleLabel
  | .revert (.lit a) (.lit b) => if a = 0 ∧ b = 0 then some revertEmptyLabel else none
  | _ => none

/-- Whether binding a variable to an expression needs no code: each use
computes it in no more bytes than a `DUP` and a push would take. -/
def small : Ir.Expr → Bool
  | .lit w => w.toNat < 2 ^ 16
  | .env e => e != .codeEnd
  | _ => false

/-- Pops and exchanges that leave exactly `targets` on a stack whose words
are `stack`, both top first: `none` pops, `some n` is `SWAPn`.  Each word
no target holds is popped: a target on top is exchanged with the deepest
such word in reach, so that those above it are popped in turn.  Then each
target is exchanged into its place.  None when a target is missing or held
twice, or a word lies beyond what an exchange reaches. -/
def gather (stack : List (Option Ir.Var)) (targets : List Ir.Var) :
    Option (List (Option Nat)) := Id.run do
  let held (st : List (Option Ir.Var)) (i : Nat) : Bool :=
    match st[i]? with
    | some (some v) => targets.contains v && st.idxOf (some v) == i
    | _ => false
  let exchange (st : List (Option Ir.Var)) (i : Nat) :=
    (st.set 0 (st[i]?.getD none)).set i (st.headD none)
  let mut st := stack
  let mut moves : Array (Option Nat) := #[]
  for _ in [0:2 * stack.length] do
    if st.isEmpty then break
    if !held st 0 then
      st := st.drop 1
      moves := moves.push none
    else
      let some i := ((List.range (min st.length 17)).reverse.find? fun i =>
          0 < i && !held st i)
        | break
      st := exchange st i
      moves := moves.push (some i)
  let want := targets.map some
  if st.length != targets.length || !want.all st.contains then return none
  for _ in [0:2 * targets.length + 1] do
    if st == want then return some moves.toList
    let p := match st.headD none with
      | some v => targets.idxOf v
      | none => 0
    let i := if p != 0 then p else ((List.range st.length).find? fun i => st[i]? != want[i]?).getD 0
    if i == 0 || i > 16 then return none
    st := exchange st i
    moves := moves.push (some i)
  return none

/-- Lands on a join point or a loop's head: the arguments on top of the
stack as it was where the landing was declared. -/
def land (to : Landing) (args : List Ir.Expr) : EmitM Unit := do
  if args.length ≠ to.params then throw "a jump with the wrong number of arguments"
  begin args
  -- Nothing above the landing's base is read after the jump.
  operands {} args
  let height := (← get).path.stack.length
  slide to.params (height - to.base - to.params)
  jump to.label

/-- Emits code, with the variables alive before each of its nodes. -/
def code : Ir.Code → Live → EmitM Unit
  | .let_ v e rest, .step _ after => do
    let g ← get
    let argument := match e with
      | .input .calldata (.lit _) => g.off.contains v
      | _ => false
    if small e || argument then
      modifyPath fun p => let p := p.hide v; { p with homes := p.homes.insert v (.again e) }
    else
      begin [e]
      expr after.live e
      define after.live v
    code rest after
  | .sload v region key rest, .step _ after => do
    step after.live [key] (if region == .persistent then .sload else .tload) (some v)
    code rest after
  | .sstore region key value rest, .step _ after => do
    step after.live [key, value] (if region == .persistent then .sstore else .tstore)
    code rest after
  | .mload v offset rest, .step _ after => do
    step after.live [offset] .mload (some v)
    code rest after
  | .mstore offset value rest, .step _ after => do
    step after.live [offset, value] .mstore
    code rest after
  | .mstore8 offset value rest, .step _ after => do
    step after.live [offset, value] .mstore8
    code rest after
  | .mcopy target source size rest, .step _ after => do
    step after.live [target, source, size] .mcopy
    code rest after
  | .calldatacopy target source size rest, .step _ after => do
    step after.live [target, source, size] .calldatacopy
    code rest after
  | .codecopy target source size rest, .step _ after => do
    step after.live [target, source, size] .codecopy
    code rest after
  | .returndatacopy target source size rest, .step _ after => do
    step after.live [target, source, size] .returndatacopy
    code rest after
  | .returndatasize v rest, .step _ after => do
    step after.live [] .returndatasize (some v)
    code rest after
  | .alloc v size rest, .step _ after => do
    -- The cell at `frame` holds the bytes allocated so far, which memory
    -- being zero at first makes none.  Where no path has allocated, that
    -- is known without reading it.
    let g ← get
    let first := g.path.unallocated
    let whole (n : Nat) := (n + 31) / 32 * 32
    modify fun g => { g with allocates := true, path := { g.path with unallocated := false } }
    let rounded : EmitM Unit := do
      match size with
      | .lit n => do
        push (whole n.toNat)
        pushed
      | size => do
        expr after.live size
        push 31
        op .add
        push 31
        op .not
        op .and
    begin [size]
    if first then
      if size != .lit 0 then
        rounded
        push g.frame
        op .mstore
        took 1 0
      modify fun g =>
        let p := g.path.hide v
        { g with
          temps := 0, path := { p with homes := p.homes.insert v (.again (.lit g.heapBase)) } }
    else
      push g.frame
      op .mload
      pushed
      if size != .lit 0 then
        rounded
        dup 2
        op .add
        push g.frame
        op .mstore
        took 1 0
      push g.heapBase
      op .add
      define after.live v
    code rest after
  | .keccak v offset size rest, .step _ after => do
    step after.live [offset, size] .keccak256 (some v)
    code rest after
  | .log topics offset size rest, .step _ after => do
    if h : topics.length < 5 then
      step after.live (offset :: size :: topics) (.log ⟨topics.length, h⟩)
    else throw "a log with more than four topics"
    code rest after
  | .call ok spec target value offset size out outSize rest, .step _ after => do
    let reads :=
      if spec.kind.noTransfer then [target, offset, size, out, outSize]
      else [target, value, offset, size, out, outSize]
    begin reads
    operands after.live reads
    match spec.gas with
    | .all => op .gas
    | .request n _ => push n
    pushed
    op (callOp spec.kind)
    took (reads.length + 1) 1
    define after.live ok
    code rest after
  | .create v value offset size salt rest, .step _ after => do
    step after.live (value :: offset :: size :: salt.toList) (createOp salt) (some v)
    code rest after
  | .extcodesize v account rest, .step _ after => do
    step after.live [account] .extcodesize (some v)
    code rest after
  | .balance v account rest, .step _ after => do
    if account == .env .address then step after.live [] .selfbalance (some v)
    else step after.live [account] .balance (some v)
    code rest after
  | .branch condition nonzero zero, .fork _ first second => do
    let live := first.live.union second.live
    match exit? nonzero, exit? zero with
    | some leave, _ =>
      begin [condition]
      expr live condition
      jumpIf (← leave)
      took 1 0
      code zero second
    | none, some leave =>
      begin [condition]
      match condition with
      | .un .iszero x => expr live x
      | condition => do
        expr live condition
        op .iszero
      jumpIf (← leave)
      took 1 0
      code nonzero first
    | none, none =>
      let taken ← fresh
      begin [condition]
      expr live condition
      jumpIf taken
      took 1 0
      let path ← getPath
      code zero second
      setPath path
      emit (.label taken)
      code nonzero first
  | .join j params body scope, .fork _ inBody inScope => do
    let label ← fresh
    let path ← getPath
    let base := path.stack.length
    setPath
      { path with
        floor := max path.floor base
        joins := (j, { label, base, params := params.length }) :: path.joins }
    code scope inScope
    let path := path.hideAll params
    setPath { path with stack := params.reverse.map Resident.named ++ path.stack, unallocated := false }
    emit (.label label)
    let kept ← keepParams inBody.live params 16
    settle inBody.live kept
    code body inBody
  | .jump j args, .leaf _ => do
    let some to := (← getPath).joins.lookup j | throw s!"a jump to the unknown join point {j}"
    -- The last parameter is on top.
    land to args.reverse
  | .loop count index state init body after, .fork _ inBody inAfter => do
    -- The stack holds the count, the index and the state, the state on top.
    let around := inBody.live.union inAfter.live
    let counter := (← get).hidden
    modify fun g => { g with hidden := g.hidden + 1 }
    let rec starts (live : Uses) : List Ir.Expr → EmitM Unit
      | [] => pure ()
      | e :: rest => do
        begin [e]
        expr (Uses.usesAll rest live) e
        -- The words of the loop keep their places: from here no variable
        -- is taken from under them, which would exchange it with the top.
        -- They are named once all are computed, from the variables around.
        modify fun g =>
          { g with
            temps := 0
            path :=
              { g.path with stack := g.path.stack.set 0 .temp, floor := g.path.stack.length } }
        starts live rest
    let floor := (← getPath).floor
    let pairs := state.zip init
    starts around (count :: .lit 0 :: pairs.map (·.2))
    let words := (pairs.map (Resident.named ·.1)).reverse ++ [.named index, .named counter]
    modifyPath fun p =>
      let p := p.hideAll (counter :: index :: state)
      { p with stack := words ++ p.stack.drop words.length, floor }
    let head ← fresh
    let done ← fresh
    -- A turn may have allocated before the head is reached again.
    let base := (← getPath).stack.length - state.length - 1
    emit (.label head)
    -- Both the count and the index must be within DUP's reach. The
    -- first turn and every back edge supply the complete state.
    let kept ← keepParams around state 14
    let path := { (← getPath) with unallocated := false }
    dup (kept.length + 2)
    dup (kept.length + 2)
    op .lt
    op .iszero
    jumpIf done
    let landing : Landing := { label := head, base, params := state.length + 1 }
    setPath { path with floor := max path.floor base, loop := some (landing, index) }
    settle inBody.live (index :: kept)
    code body inBody
    setPath path
    emit (.label done)
    settle inAfter.live kept
    code after inAfter
  | .continue_ state, .leaf _ => do
    let some (to, index) := (← getPath).loop | throw "the end of a turn outside a loop"
    land to (state.reverse ++ [.bin .add (.var index) (.lit 1)])
  | .proc p params body scope, .step _ inScope => do
    let entry ← fresh
    let path ← getPath
    modify fun g =>
      { g with bodies := g.bodies.push { entry, params, code := body, procs := path.procs } }
    setPath { path with procs := (p, { entry, params := params.length }) :: path.procs }
    code scope inScope
  | .invoke p args results rest, .step _ after => do
    let some callee := (← getPath).procs.lookup p
      | throw s!"an invocation of the unknown procedure {p}"
    if args.length ≠ callee.params then throw "an invocation with the wrong number of arguments"
    match (← get).arities.lookup callee.entry with
    | some n =>
      if n ≠ results.length then
        throw "invocations of a procedure with different numbers of results"
    | none => modify fun g => { g with arities := (callee.entry, results.length) :: g.arities }
    modify fun g =>
      let fresh := g.path.unallocated && (g.entered.lookup callee.entry).getD true
      { g with entered := (callee.entry, fresh) :: g.entered.filter (·.1 != callee.entry) }
    begin args
    -- The last argument on top, then where the procedure returns.
    operands after.live args.reverse
    let back ← fresh
    emit (.call callee.entry back args.length results.length)
    emit (.label back)
    took args.length results.length
    -- The procedure may have allocated memory.
    modify fun g =>
      let p := g.path.hideAll results
      { g with
        temps := 0
        path :=
          { p with
            stack := results.reverse.map Resident.named ++ p.stack.drop results.length
            unallocated := false } }
    settle after.live results
    code rest after
  | .yield results, .leaf _ => do
    let some (ret, count) := (← getPath).ret | throw "a yield outside a procedure"
    if results.length ≠ count then throw "a yield of the wrong number of results"
    -- Results that are words of the stack are gathered in place, under the
    -- last results when those are constants, each pushed under `ret` after.
    let path ← getPath
    let constant (x : Ir.Expr) : Bool := match x with
      | .var v => match path.homes.get? v with
        | some (.again _) => true
        | _ => false
      | .lit _ | .env _ => true
      | _ => false
    let pushedAfter := (results.reverse.takeWhile constant).reverse
    let kept := results.take (results.length - pushedAfter.length)
    if let some vars := kept.mapM fun | .var v => some v | _ => none then
      if let some moves := gather (path.stack.map Resident.name?) (ret :: vars.reverse) then
        for m in moves do
          match m with
          | some n => swap n
          | none => op .pop
        setPath { path with stack := (ret :: vars.reverse).map Resident.named }
        for x in pushedAfter do
          begin [x]
          expr {} x
          swap 1
        emit .leave
        return
    -- Where the procedure returns would sink beyond reach under the
    -- results: the words that no result reads are dropped first.
    if let some depth := path.stack.idxOf? (.named ret) then
      if depth + 1 + count > 16 then
        let reads := (Uses.usesAll results).vars.toList.filter (path.stack.contains <| .named ·)
        if let some moves := gather (path.stack.map Resident.name?) (ret :: reads) then
          for m in moves do
            match m with
            | some n => swap n
            | none => op .pop
          setPath { path with stack := (ret :: reads).map Resident.named }
    -- It is pushed on top of the results and exchanged under them.
    if count ≥ 16 then
      throw s!"a yield of {count} results buries where the procedure returns beyond DUP's reach"
    begin (.var ret :: results)
    -- Where the procedure returns on top of the results, the last under it;
    -- nothing else of the procedure's words stays.
    operands {} (.var ret :: results.reverse)
    let height := (← get).path.stack.length
    slide (count + 1) (height - (count + 1))
    emit .leave
  | .stop, _ => op .stop
  | .ret offset size, _ => do
    begin [offset, size]
    operands {} [offset, size]
    op .return
  | .revert offset size, _ => do
    match exit? (.revert offset size) with
    | some leave => jump (← leave)
    | none =>
      begin [offset, size]
      operands {} [offset, size]
      op .revert
  | .limit .., _ => do jump (← panicLabel 0x41)
  | .panic n, _ => do jump (← panicLabel n)
  | .bubble, _ => do jump (← bubbleLabel)
  | .deploy, _ => do
    -- The runtime code follows the creation code.
    let size := (← get).runtimeSize
    push size
    emit (.pushEnd 0)
    op (.push 0 0)
    op .codecopy
    push size
    op (.push 0 0)
    op .return
  | _, _ => throw "the variables alive do not have the shape of the code"

/-- Emits the body of each procedure invoked, once, with those its bodies
invoke.  A body is entered with where it returns on top of its arguments,
the last argument under it, and returns with that address on top of its
results, the last result under it: no other word of the stack it was
entered with or of its own stays.  A body invokes only procedures declared
before it, so the last declared of those invoked is emitted first and each
body after all its invocations: it knows that nothing has allocated when
nothing had at any of them. -/
def procedures : EmitM Unit := do
  for _ in [0:65536] do
    let g ← get
    let some b := g.bodies.reverse.find? fun b =>
        g.arities.any (·.1 == b.entry) && !g.done.contains b.entry
      | break
    let ret := g.hidden
    modify fun g =>
      { g with
        hidden := g.hidden + 1, done := b.entry :: g.done
        bases := (b.entry, g.cells) :: g.bases }
    let live := alive [] {} (({} : Uses).insert ret) b.code
    setPath
      { procs := b.procs, ret := some (ret, (g.arities.lookup b.entry).getD 0)
        stack := .named ret :: b.params.reverse.map Resident.named
        unallocated := (g.entered.lookup b.entry).getD false
        cellBase := g.cells }
    emit (.label b.entry)
    settle live.live (ret :: b.params)
    code b.code live

/-- How many words the body of a procedure pops before it returns, emitted
alone: from the procedures it may invoke with the number of their
parameters, its parameters, the number of its results and its code. -/
def leftover (procs : Array (Ir.Proc × Nat)) (params : List Ir.Var) (results : Nat)
    (body : Ir.Code) : Option Nat :=
  let ret : Ir.Var := 2 ^ 48
  let callees := procs.toList.mapIdx fun i (p, n) => (p, ({ entry := i, params := n } : Callee))
  let start : Emitter :=
    { nextLabel := procs.size, hidden := ret + 1
      path :=
        { procs := callees, ret := some (ret, results)
          stack := .named ret :: params.reverse.map Resident.named, unallocated := false } }
  match (code body (alive [] {} (({} : Uses).insert ret) body)).run start with
  | .ok (_, g) =>
    let tail := (g.code.toList.reverse.dropWhile (· != .leave)).drop 1
    some (tail.takeWhile (fun i => i == .op .pop || i matches .op (.swap _))
      |>.filter (· == .op .pop)).length
  | .error _ => none

/-- The shared exits a piece of code jumped to. -/
def exits : EmitM Unit := do
  let g ← get
  if let some l := g.bubble then
    emit (.label l)
    op .returndatasize
    op (.push 0 0)
    op (.push 0 0)
    op .returndatacopy
    op .returndatasize
    op (.push 0 0)
    op .revert
  if let some l := g.revertEmpty then
    emit (.label l)
    op (.push 0 0)
    op (.push 0 0)
    op .revert
  for (n, l) in g.panics do
    emit (.label l)
    -- Panic(uint256), whose selector is 0x4e487b71.
    push 0x4e487b71
    op (.push 0 0)
    op .mstore
    push n
    push 0x20
    op .mstore
    push 0x24
    push 0x1c
    op .revert

/-- How many variables a first pass finds beyond the reach of `DUP`. -/
def beyond (program : Ir.Code) : Except String Nat := do
  let hidden := (program.free.foldl max 0) + 1000000
  let (_, g) ← (do code program (alive [] {} {} program); procedures).run { hidden }
  return g.far.size

/-- The state after the last pass of emission of intermediate code that uses
memory as scratch up to `scratch`, and deploys runtime code of `runtimeSize`
bytes appended to it.  When some variable was used deeper than `DUP`
reaches, the code is emitted again with those variables off the stack. -/
def emission (program : Ir.Code) (scratch : Nat) (runtimeSize : Nat := 0) :
    Except String Emitter := do
  let live := alive [] {} {} program
  let frame := 32 * ((scratch + 31) / 32)
  let hidden := (program.free.foldl max 0) + 1
  let rec attempt (fuel : Nat) (retain : Bool) (off : VarSet) (heapBase : Nat) : Except String Emitter := do
    let (_, g) ← (do code program live; procedures; exits).run
      { off, retain, frame, heapBase, runtimeSize, hidden := hidden + 1000000 }
    -- Allocated memory starts after the cell that counts it and the cells
    -- of variables, which this pass counted.
    let base := frame + 32 * (g.cells + 1)
    if g.retained && (g.lost || !g.far.isEmpty) then
      if let n + 1 := fuel then return ← attempt n false off heapBase
    if g.far.isEmpty && g.lost then
      throw "where a procedure returns is beyond the 16 words DUP reaches under its results"
    if g.far.isEmpty && (!g.allocates || base == heapBase) then return g
    match fuel with
    | 0 => throw "a variable is beyond the 16 words DUP reaches with the others off the stack"
    | fuel + 1 => attempt fuel retain (g.far.foldl (·.insert ·) off) base
  attempt 17 true {} (frame + 32)

/-- The assembly of intermediate code that uses memory as scratch up to
`scratch`, and deploys runtime code of `runtimeSize` bytes appended to it. -/
def emitted (program : Ir.Code) (scratch : Nat) (runtimeSize : Nat := 0) :
    Except String (Array Instr) :=
  (·.code) <$> emission program scratch runtimeSize

end Omegyu.Compile.Emit
