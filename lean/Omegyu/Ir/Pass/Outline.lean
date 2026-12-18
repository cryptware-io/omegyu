import Std.Data.HashMap
import Std.Data.HashSet
import Omegyu.Ir.Pass.Checks
import Omegyu.Ir.Pass.Outline.Valid

/-!
# Sharing repeated code

Runs of statements that recur in a program, alike up to the names of their
variables and join points and to some of their literals, become procedures
that each place invokes (`Code.share`).  A statement is code with one way
to the code after it: a step, a branch whose other arm only rejects, a join
point whose scope ends only by jumping to it, a loop whose body ends only by
continuing it.  So a run leaves only to the code after it, and what rejects
inside it still ends the call.  A procedure's parameters are the variables
its run reads from before it, then the literals at which its places differ;
its results are the variables the run binds that the code after some place
reads.

The choice is the reference compiler's (`Omegyu.Evm.Optimize.Outline`): a
run pays when the bytes it saves, at a deposit per byte, outweigh the gas
its calls and results add over the runs of the code (`Prices`), counting a
place in a loop at each of four turns and a place in a procedure at each
call.  Statements are grouped by their shape, names and literals erased;
groups that share a prefix are refined statement by statement, from a hash
of each shape, so no two places are compared pairwise.  A round makes the
runs within a quarter of the best gain that do not overlap procedures, and
the next round looks again, inside the new procedures too, for at most 32.

Unlike the reference, the estimate leaves out a rejecting arm that reads no
variable and code that is the same from each place to its halts, which the
assembly merges anyway; it prices a check that a call keeps from fusing with
its neighbour (`Code.fuse` runs last); and a run is dropped when the words
its body pops before it returns, which the compiler counts by emitting the
body (`Prices.left`), cost more than it gains.

Procedures are declared at the top of the program, each around those that
invoke it.  A program that declares a procedure elsewhere stays as it is.
The search (`Outline.search`) is not proved: `Code.share` keeps its answer
only when `Outline.valid` accepts it (`Outline/Valid.lean`).
-/

namespace Omegyu.Ir.Outline

open Std (HashMap HashSet)

/-- What a call costs and what code weighs: the deposit of a byte, the runs
that weigh gas against it, the bytes of a call (two pushes, a jump and the
return's `JUMPDEST`), the moves its site adds, the deepest word the stack
reaches, below which a call passes and a procedure returns fewer, and the
bytes and gas of a check that a call keeps from fusing with the next
(`Code.fuse`): a conditional jump to the revert instead of an `OR`. -/
structure Prices where
  deposit : Int := 200
  runs : Int := 200
  callBytes : Int := 8
  moves : Int := 0
  reach : Nat := 16
  unfusedBytes : Int := 3
  unfusedGas : Int := 10
  callGas : Int := 27
  moveGas : Int := 3
  pushGas : Int := 3
  /-- The gas of a word that a procedure pops before it returns. -/
  popGas : Int := 2
  /-- How many words a procedure's body leaves under its results, to pop
  before it returns, when the compiler can tell: from the procedures it may
  invoke with the number of their parameters, its parameters, the number of
  its results and its code. -/
  left : Array (Proc × Nat) → List Var → Nat → Code → Option Nat := fun _ _ _ _ => none

/-- The bytes of code that a unit of size stands for. -/
def bytesPerUnit : Int := 2

/-- The bytes a procedure must save beyond its estimate, which is off by
about as much for a run of a few statements. -/
def margin : Int := 16

/-- The turns a loop is taken to make. -/
def loopTurns : Nat := 4

/-- The most rounds. -/
def maximumRounds : Nat := 32

/-! ## Statements -/

/-- Where the code after a statement goes. -/
def hole : Code := .yield []

/-- Whether every path of code rejects, or halts when `halts`, jumps to one
of `joins` or, when `turn`, continues the loop whose body it is. -/
def closed (turn : Bool) (joins : List Join) (halts : Bool) : Code → Bool
  | .let_ _ _ r | .sload _ _ _ r | .sstore _ _ _ r | .mload _ _ r | .mstore _ _ r
  | .mstore8 _ _ r | .mcopy _ _ _ r | .calldatacopy _ _ _ r | .codecopy _ _ _ r
  | .returndatacopy _ _ _ r | .returndatasize _ r | .alloc _ _ r | .keccak _ _ _ r
  | .log _ _ _ r | .call _ _ _ _ _ _ _ _ r | .create _ _ _ _ _ r
  | .extcodesize _ _ r | .balance _ _ r
  | .invoke _ _ _ r | .proc _ _ _ r => closed turn joins halts r
  | .branch _ a b => closed turn joins halts a && closed turn joins halts b
  | .join j _ body scope =>
    closed turn joins halts body && closed turn (j :: joins) halts scope
  | .jump j _ => joins.contains j
  | .loop _ _ _ _ body after => closed true joins halts body && closed turn joins halts after
  | .continue_ _ => turn
  | .revert .. | .panic _ | .limit .. | .bubble => true
  | .stop | .ret .. | .deploy => halts
  | .yield _ => false

/-- The statement code starts with, with `hole` for the code after it, and
that code; none when the code ends a spine. -/
def uncons : Code → Option (Code × Code)
  | .let_ v e r => some (.let_ v e hole, r)
  | .sload v g k r => some (.sload v g k hole, r)
  | .sstore g k w r => some (.sstore g k w hole, r)
  | .mload v o r => some (.mload v o hole, r)
  | .mstore o w r => some (.mstore o w hole, r)
  | .mstore8 o w r => some (.mstore8 o w hole, r)
  | .mcopy a b n r => some (.mcopy a b n hole, r)
  | .calldatacopy a b n r => some (.calldatacopy a b n hole, r)
  | .codecopy a b n r => some (.codecopy a b n hole, r)
  | .returndatacopy a b n r => some (.returndatacopy a b n hole, r)
  | .returndatasize v r => some (.returndatasize v hole, r)
  | .alloc v n r => some (.alloc v n hole, r)
  | .keccak v o n r => some (.keccak v o n hole, r)
  | .log ts o n r => some (.log ts o n hole, r)
  | .call ok st t w o n out outSize r => some (.call ok st t w o n out outSize hole, r)
  | .create v w o n salt r => some (.create v w o n salt hole, r)
  | .extcodesize v a r => some (.extcodesize v a hole, r)
  | .balance v a r => some (.balance v a hole, r)
  | .invoke p args results r => some (.invoke p args results hole, r)
  | .branch c a b =>
    if closed false [] false a then some (.branch c a hole, b)
    else if closed false [] false b then some (.branch c hole b, a)
    else none
  | .join j ps body scope =>
    if closed false [j] false scope then some (.join j ps hole scope, body) else none
  | .loop n i st init body after =>
    if closed true [] false body then some (.loop n i st init body hole, after) else none
  | _ => none

/-- A statement with code after it. -/
def plug : Code → Code → Code
  | .let_ v e _, r => .let_ v e r
  | .sload v g k _, r => .sload v g k r
  | .sstore g k w _, r => .sstore g k w r
  | .mload v o _, r => .mload v o r
  | .mstore o w _, r => .mstore o w r
  | .mstore8 o w _, r => .mstore8 o w r
  | .mcopy a b n _, r => .mcopy a b n r
  | .calldatacopy a b n _, r => .calldatacopy a b n r
  | .codecopy a b n _, r => .codecopy a b n r
  | .returndatacopy a b n _, r => .returndatacopy a b n r
  | .returndatasize v _, r => .returndatasize v r
  | .alloc v n _, r => .alloc v n r
  | .keccak v o n _, r => .keccak v o n r
  | .log ts o n _, r => .log ts o n r
  | .call ok st t w o n out outSize _, r => .call ok st t w o n out outSize r
  | .create v w o n salt _, r => .create v w o n salt r
  | .extcodesize v a _, r => .extcodesize v a r
  | .balance v a _, r => .balance v a r
  | .invoke p args results _, r => .invoke p args results r
  | .branch c a (.yield []), r => .branch c a r
  | .branch c _ b, r => .branch c r b
  | .join j ps _ scope, r => .join j ps r scope
  | .loop n i st init body _, r => .loop n i st init body r
  | c, _ => c

/-- The code inside a statement. -/
def inner : Code → Option Code
  | .branch _ a (.yield []) => some a
  | .branch _ _ b => some b
  | .join _ _ _ scope => some scope
  | .loop _ _ _ _ body _ => some body
  | _ => none

/-- A statement with other code inside it. -/
def setInner : Code → Code → Code
  | .branch c _ (.yield []), x => .branch c x hole
  | .branch c _ _, x => .branch c hole x
  | .join j ps _ _, x => .join j ps hole x
  | .loop n i st init _ _, x => .loop n i st init x hole
  | s, _ => s

/-- The codes of the code that ends a spine. -/
def parts : Code → List Code
  | .branch _ a b => [a, b]
  | .join _ _ body scope => [body, scope]
  | .loop _ _ _ _ body after => [body, after]
  | _ => []

/-- The code that ends a spine with other codes. -/
def setParts : Code → List Code → Code
  | .branch c _ _, [a, b] => .branch c a b
  | .join j ps _ _, [body, scope] => .join j ps body scope
  | .loop n i st init _ _, [body, after] => .loop n i st init body after
  | c, _ => c

/-- The expressions a node reads itself. -/
def own : Code → List Expr
  | .let_ _ e _ => [e]
  | .sload _ _ k _ => [k]
  | .sstore _ k w _ => [k, w]
  | .mload _ o _ => [o]
  | .mstore o w _ | .mstore8 o w _ => [o, w]
  | .mcopy a b n _ | .calldatacopy a b n _ | .codecopy a b n _ | .returndatacopy a b n _ =>
    [a, b, n]
  | .alloc _ n _ => [n]
  | .keccak _ o n _ => [o, n]
  | .log ts o n _ => ts ++ [o, n]
  | .create _ w o n salt _ => w :: o :: n :: salt.toList
  | .call _ _ t w o n out outSize _ => [t, w, o, n, out, outSize]
  | .extcodesize _ a _ | .balance _ a _ => [a]
  | .branch c _ _ => [c]
  | .jump _ xs | .invoke _ xs _ _ | .continue_ xs | .yield xs => xs
  | .loop n _ _ init _ _ => n :: init
  | .ret o n | .revert o n | .limit _ o n => [o, n]
  | _ => []

/-- The variables a statement binds for the code after it. -/
def binds : Code → List Var
  | .let_ v .. | .sload v .. | .mload v .. | .returndatasize v _ | .alloc v .. | .keccak v ..
  | .create v .. | .call v .. | .extcodesize v .. | .balance v .. => [v]
  | .invoke _ _ results _ => results
  | .join _ ps _ _ => ps
  | .loop _ _ st _ _ _ => st
  | _ => []

/-! ## Sizes and variables -/

/-- The nodes of an expression. -/
def exprSize : Expr → Nat
  | .lit _ | .var _ | .env _ => 1
  | .input _ x | .un _ x => 1 + exprSize x
  | .bin _ x y => 1 + exprSize x + exprSize y
  | .tern _ x y z => 1 + exprSize x + exprSize y + exprSize z

def sizes (es : List Expr) : Nat := es.foldl (· + exprSize ·) 0

/-- The units of code: its nodes and those of their expressions, and an
allocation's guards and move of the heap's counter beyond them. -/
def units : Code → Nat
  | .let_ _ e r | .sload _ _ e r | .mload _ e r | .extcodesize _ e r | .balance _ e r =>
    1 + exprSize e + units r
  | .sstore _ a b r | .mstore a b r | .mstore8 a b r | .keccak _ a b r =>
    1 + exprSize a + exprSize b + units r
  | .mcopy a b n r | .calldatacopy a b n r | .codecopy a b n r | .returndatacopy a b n r =>
    1 + sizes [a, b, n] + units r
  | .returndatasize _ r => 1 + units r
  | .alloc _ n r =>
    let guards := match n with
      | .lit w => if w = 0 then 0 else 6
      | _ => 13
    1 + exprSize n + guards + units r
  | .log ts o n r => 1 + sizes (o :: n :: ts) + units r
  | .create _ w o n salt r => 1 + sizes (w :: o :: n :: salt.toList) + units r
  | .call _ _ t w o n out outSize r => 1 + sizes [t, w, o, n, out, outSize] + units r
  | .invoke _ xs _ r => 1 + sizes xs + units r
  | .branch c a b => 1 + exprSize c + units a + units b
  | .join _ _ body scope | .proc _ _ body scope => 1 + units body + units scope
  | .loop n _ _ init body after => 1 + sizes (n :: init) + units body + units after
  | .jump _ xs | .continue_ xs | .yield xs => 1 + sizes xs
  | .ret o n | .revert o n => 1 + exprSize o + exprSize n
  | .stop | .panic _ | .limit .. | .bubble | .deploy => 1

/-- A set with the variables some expressions read. -/
def reading (s : HashSet Var) (es : List Expr) : HashSet Var :=
  es.foldl (fun s e => e.free.foldl (·.insert ·) s) s

def without (s : HashSet Var) (vs : List Var) : HashSet Var := vs.foldl (·.erase ·) s

def union (a b : HashSet Var) : HashSet Var := b.fold (·.insert ·) a

/-- The variables a statement reads, given those its code inside reads. -/
def statementReads (s : Code) (inside : HashSet Var) : HashSet Var :=
  match s with
  | .branch c _ _ => reading inside [c]
  | .join .. => inside
  | .loop n i st init _ _ => reading (without inside (i :: st)) (n :: init)
  | s => reading {} (own s)

/-- The variables the code that ends a spine reads, given those its codes
read. -/
def endReads (e : Code) (inside : List (HashSet Var)) : HashSet Var :=
  match e, inside with
  | .branch c _ _, [a, b] => reading (union a b) [c]
  | .join _ ps _ _, [body, scope] => union (without body ps) scope
  | .loop n i st init _ _, [body, after] =>
    reading (union (without body (i :: st)) (without after st)) (n :: init)
  | e, _ => reading {} (own e)

/-- The codes right inside a node. -/
def children : Code → List Code
  | .let_ _ _ r | .sload _ _ _ r | .sstore _ _ _ r | .mload _ _ r | .mstore _ _ r
  | .mstore8 _ _ r | .mcopy _ _ _ r | .calldatacopy _ _ _ r | .codecopy _ _ _ r
  | .returndatacopy _ _ _ r | .returndatasize _ r | .alloc _ _ r | .keccak _ _ _ r
  | .log _ _ _ r | .call _ _ _ _ _ _ _ _ r | .create _ _ _ _ _ r
  | .extcodesize _ _ r | .balance _ _ r
  | .invoke _ _ _ r => [r]
  | .branch _ a b | .join _ _ a b | .proc _ _ a b | .loop _ _ _ _ a b => [a, b]
  | _ => []

/-- The variables a node binds, for any code. -/
def binders : Code → List Var
  | .loop _ i st _ _ _ => i :: st
  | .proc _ ps _ _ => ps
  | c => binds c

/-- Numbers above every variable, join point and procedure that code names. -/
structure Bounds where
  var : Nat := 0
  join : Nat := 0
  proc : Nat := 0

def exprBound : Expr → Nat
  | .var v => v + 1
  | .lit _ | .env _ => 0
  | .input _ x | .un _ x => exprBound x
  | .bin _ x y => max (exprBound x) (exprBound y)
  | .tern _ x y z => max (exprBound x) (max (exprBound y) (exprBound z))

/-- `Bounds` grown by what code names. -/
partial def bounds (b : Bounds) (c : Code) : Bounds :=
  let var := (own c).foldl (fun m e => max m (exprBound e)) b.var
  let var := (binders c).foldl (fun m v => max m (v + 1)) var
  let join := match c with
    | .join j .. | .jump j _ => max b.join (j + 1)
    | _ => b.join
  let proc := match c with
    | .proc p .. | .invoke p .. => max b.proc (p + 1)
    | _ => b.proc
  (children c).foldl bounds { var, join, proc }

/-- Whether code declares a procedure. -/
partial def declares (c : Code) : Bool :=
  match c with
  | .proc .. => true
  | c => (children c).any declares

/-- The procedures code invokes. -/
partial def invoked (acc : Array Proc) (c : Code) : Array Proc :=
  let acc := match c with
    | .invoke p .. => if acc.contains p then acc else acc.push p
    | _ => acc
  (children c).foldl invoked acc

/-! ## Spines -/

/-- Statements one after the other, down to code that is not one. -/
structure Spine where
  stmts : Array Code := #[]
  /-- The spine inside each statement, if it has code inside. -/
  inner : Array (Option Nat) := #[]
  stop : Code := .stop
  /-- The spines of the codes of `stop`. -/
  ends : Array Nat := #[]
  /-- The units of the statements before each index. -/
  before : Array Nat := #[0]
  /-- The variables read from each statement on, and at the last index from
  `stop` on. -/
  live : Array (HashSet Var) := #[]
  /-- The spine this one lies in and where: the index of the statement that
  holds it, or the number of statements for a code of `stop`. -/
  parent : Option (Nat × Nat) := none
  deriving Inhabited

/-- Cuts code into spines, numbered in preorder; the number of the first. -/
partial def grow (code : Code) (parent : Option (Nat × Nat)) : StateM (Array Spine) Nat := do
  let id := (← get).size
  modify (·.push {})
  let mut stmts : Array Code := #[]
  let mut here := code
  let mut more := true
  while more do
    match uncons here with
    | some (s, rest) =>
      stmts := stmts.push s
      here := rest
    | none => more := false
  let mut inside : Array (Option Nat) := #[]
  for h : k in [0:stmts.size] do
    match Outline.inner stmts[k] with
    | some c => inside := inside.push (some (← grow c (some (id, k))))
    | none => inside := inside.push none
  let mut ends : Array Nat := #[]
  for c in parts here do
    ends := ends.push (← grow c (some (id, stmts.size)))
  let spines ← get
  let free (s : Nat) : HashSet Var := (spines[s]?.bind (·.live[0]?)).getD {}
  let n := stmts.size
  let mut live := Array.replicate (n + 1) (endReads here (ends.toList.map free))
  for j in [0:n] do
    let k := n - 1 - j
    let s := stmts[k]!
    let inner := match inside[k]! with
      | some c => free c
      | none => {}
    live := live.set! k (union (statementReads s inner) (without live[k + 1]! (binds s)))
  -- A rejecting arm that reads no variable is emitted alike at every place,
  -- and the assembly merges its copies: a run saves only the jump to it.
  let weight (k : Nat) : Nat :=
    let s := stmts[k]!
    let merged := match s, inside[k]! with
      | .branch .., some c =>
        if (free c).isEmpty then ((Outline.inner s).map units).getD 1 - 1 else 0
      | _, _ => 0
    units s - 1 - merged
  let before := (List.range n).foldl (fun acc k => acc.push (acc.back! + weight k)) #[0]
  modify fun a => a.set! id { stmts, inner := inside, stop := here, ends, before, live, parent }
  return id

/-- The code of a spine, with runs of its statements replaced: each cut by
where it starts, how many statements it takes and what replaces them. -/
partial def fell (spines : Array Spine) (cuts : HashMap Nat (Array (Nat × Nat × Code)))
    (s : Nat) : Code := Id.run do
  let spine := spines[s]!
  let last := setParts spine.stop (spine.ends.toList.map (fell spines cuts))
  let here := ((cuts[s]?.getD #[]).toList.mergeSort fun a b => a.1 ≤ b.1).toArray
  let mut out : Array Code := #[]
  let mut k := 0
  let mut next := 0
  while k < spine.stmts.size do
    match here[next]? with
    | some (at_, count, replacement) =>
      if at_ == k then
        out := out.push replacement
        k := k + count
        next := next + 1
        continue
    | none => pure ()
    let st := spine.stmts[k]!
    out := out.push <| match spine.inner[k]! with
      | some c => setInner st (fell spines cuts c)
      | none => st
    k := k + 1
  return out.foldr plug last

/-! ## Runs up to names -/

/-- A statement of a run, its names numbered in the order of the run. -/
structure Numbered where
  /-- The statement with its variables and join points numbered. -/
  code : Code
  /-- What two statements of runs agree on exactly when the runs are the
  same up to names and the literals a parameter may take. -/
  key : Array Nat
  /-- The variables from before the run that it is the first to read, each
  with its number. -/
  captures : Array (Var × Nat)
  /-- The variables it binds for the code after it, each with its number. -/
  binds : Array (Var × Nat)
  /-- The literals a parameter may take, in order. -/
  constants : Array U256
  deriving Inhabited

/-- The names given so far in a run. -/
structure Namer where
  /-- The variables the run binds, in scope. -/
  vars : HashMap Var Nat := {}
  /-- The variables from before the run. -/
  captured : HashMap Var Nat := {}
  joins : HashMap Join Nat := {}
  next : Nat
  nextJoin : Nat
  captures : Array (Var × Nat) := #[]
  key : Array Nat := #[]
  constants : Array U256 := #[]
  /-- Names and literals left out of the key: a statement's shape. -/
  blank : Bool := false
  /-- For each literal a parameter may take, in order, the parameter that
  takes it, numbered from `first`. -/
  marks : Array (Option Nat) := #[]
  first : Nat := 0

abbrev NameM := StateM Namer

def token (n : Nat) : NameM Unit := modify fun s => { s with key := s.key.push n }

/-- A token of a name, left out of a shape. -/
def nameToken (n : Nat) : NameM Unit := do
  token (if (← get).blank then 0 else n)

def fresh : NameM Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

/-- Binds a variable for the code in scope. -/
def bindAs (v : Var) (n : Nat) : NameM Unit :=
  modify fun s => { s with vars := s.vars.insert v n }

def bindVar (v : Var) : NameM Var := do
  let n ← fresh
  bindAs v n
  nameToken n
  return n

def useVar (v : Var) : NameM Var := do
  let s ← get
  let n ← match s.vars[v]? with
    | some n => pure n
    | none => match s.captured[v]? with
      | some n => pure n
      | none => do
        let n ← fresh
        modify fun s =>
          { s with captured := s.captured.insert v n, captures := s.captures.push (v, n) }
        pure n
  nameToken n
  return n

def bindJoin (j : Join) : NameM Join := do
  let n ← modifyGet fun s => (s.nextJoin, { s with nextJoin := s.nextJoin + 1 })
  modify fun s => { s with joins := s.joins.insert j n }
  nameToken n
  return n

def useJoin (j : Join) : NameM Join := do
  match (← get).joins[j]? with
  | some n =>
    nameToken n
    return n
  | none =>
    -- Not in a run's statements, which are closed.
    token 0
    token j
    return j

/-- Runs with the variables and join points in scope restored after. -/
def inScope (f : NameM α) : NameM α := do
  let saved ← get
  let x ← f
  modify fun s => { s with vars := saved.vars, joins := saved.joins }
  return x

/-- An expression renamed; its literals erased from the key and, when
`literal`, given to the parameter marked, if any. -/
def expr (literal : Bool) : Expr → NameM Expr
  | .lit w => do
    token 0
    if literal then
      let s ← get
      let k := s.constants.size
      set { s with constants := s.constants.push w }
      match s.marks[k]? with
      | some (some p) => return .var (s.first + p)
      | _ => return .lit w
    else
      token w.toNat
      return .lit w
  | .var v => do
    token 1
    return .var (← useVar v)
  | .env e => do
    token 2
    token e.ctorIdx
    return .env e
  | .input op x => do
    token 3
    token op.ctorIdx
    return .input op (← expr literal x)
  | .un o x => do
    token 4
    token o.ctorIdx
    return .un o (← expr literal x)
  | .bin o x y => do
    token 5
    token o.ctorIdx
    let x ← expr literal x
    return .bin o x (← expr literal y)
  | .tern o x y z => do
    token 6
    token o.ctorIdx
    let x ← expr literal x
    let y ← expr literal y
    return .tern o x y (← expr literal z)

def exprs (es : List Expr) : NameM (List Expr) := do
  token es.length
  es.mapM (expr true)

def bindVars (vs : List Var) : NameM (List Var) := do
  token vs.length
  vs.mapM bindVar

/-- Code renamed, each code inside in its own scope. -/
partial def code (c : Code) : NameM Code := do
  token c.ctorIdx
  match c with
  | .let_ v e r =>
    let e ← expr true e
    let v ← bindVar v
    return .let_ v e (← code r)
  | .sload v g k r =>
    token g.ctorIdx
    let k ← expr true k
    let v ← bindVar v
    return .sload v g k (← code r)
  | .sstore g k w r =>
    token g.ctorIdx
    let k ← expr true k
    let w ← expr true w
    return .sstore g k w (← code r)
  | .mload v o r =>
    let o ← expr true o
    let v ← bindVar v
    return .mload v o (← code r)
  | .mstore o w r =>
    let o ← expr true o
    let w ← expr true w
    return .mstore o w (← code r)
  | .mstore8 o w r =>
    let o ← expr true o
    let w ← expr true w
    return .mstore8 o w (← code r)
  | .mcopy a b n r =>
    let a ← expr true a
    let b ← expr true b
    let n ← expr true n
    return .mcopy a b n (← code r)
  | .calldatacopy a b n r =>
    let a ← expr true a
    let b ← expr true b
    let n ← expr true n
    return .calldatacopy a b n (← code r)
  | .codecopy a b n r =>
    let a ← expr true a
    let b ← expr true b
    let n ← expr true n
    return .codecopy a b n (← code r)
  | .returndatacopy a b n r =>
    let a ← expr true a
    let b ← expr true b
    let n ← expr true n
    return .returndatacopy a b n (← code r)
  | .returndatasize v r =>
    let v ← bindVar v
    return .returndatasize v (← code r)
  | .alloc v n r =>
    -- A literal size lets the buffer be static: it stays.
    let n ← expr false n
    let v ← bindVar v
    return .alloc v n (← code r)
  | .keccak v o n r =>
    let o ← expr true o
    let n ← expr true n
    let v ← bindVar v
    return .keccak v o n (← code r)
  | .log ts o n r =>
    let ts ← exprs ts
    let o ← expr true o
    let n ← expr true n
    return .log ts o n (← code r)
  | .create v w o n salt r =>
    token (if salt.isSome then 1 else 0)
    let w ← expr true w
    let o ← expr true o
    let n ← expr true n
    let salt ← salt.mapM (expr true)
    let v ← bindVar v
    return .create v w o n salt (← code r)
  | .call ok st t w o n out outSize r =>
    token (match st.kind with | .ordinary => 0 | .static => 1 | .delegate => 2)
    token (match st.gas with | .all => 0 | .request n _ => n + 1)
    let t ← expr true t
    let w ← expr true w
    let o ← expr true o
    let n ← expr true n
    let out ← expr true out
    let outSize ← expr true outSize
    let ok ← bindVar ok
    return .call ok st t w o n out outSize (← code r)
  | .extcodesize v a r =>
    let a ← expr true a
    let v ← bindVar v
    return .extcodesize v a (← code r)
  | .balance v a r =>
    let a ← expr true a
    let v ← bindVar v
    return .balance v a (← code r)
  | .invoke p args results r =>
    token p
    let args ← exprs args
    let results ← bindVars results
    return .invoke p args results (← code r)
  | .branch c a b =>
    let c ← expr true c
    let a ← inScope (code a)
    return .branch c a (← inScope (code b))
  | .join j ps body scope =>
    let saved ← get
    let ps ← bindVars ps
    let body ← code body
    modify fun s => { s with vars := saved.vars, joins := saved.joins }
    let j ← bindJoin j
    let scope ← code scope
    modify fun s => { s with vars := saved.vars, joins := saved.joins }
    return .join j ps body scope
  | .jump j args =>
    let j ← useJoin j
    return .jump j (← exprs args)
  | .loop n i st init body after =>
    let n ← expr true n
    let init ← exprs init
    let saved ← get
    let i ← bindVar i
    let st' ← bindVars st
    let body ← code body
    modify fun s => { s with vars := saved.vars, joins := saved.joins }
    (st.zip st').forM fun (v, n) => bindAs v n
    let after ← code after
    modify fun s => { s with vars := saved.vars, joins := saved.joins }
    return .loop n i st' init body after
  | .continue_ xs => return .continue_ (← exprs xs)
  | .yield xs => return .yield (← exprs xs)
  | .ret o n =>
    let o ← expr true o
    return .ret o (← expr true n)
  | .revert o n =>
    let o ← expr true o
    return .revert o (← expr true n)
  | .limit b p n =>
    token b.ctorIdx
    if let .minimum bytes := b then token bytes
    let p ← expr false p
    return .limit b p (← expr false n)
  | .panic k =>
    token k
    return .panic k
  | c => return c

/-- A statement renamed, and the variables it binds for the code after it
with their numbers, which stay in scope. -/
def statement (s : Code) : NameM (Code × Array (Var × Nat)) := do
  match s with
  | .branch c a (.yield []) =>
    token 100
    let c ← expr true c
    return (.branch c (← inScope (code a)) hole, #[])
  | .branch c _ b =>
    token 101
    let c ← expr true c
    return (.branch c hole (← inScope (code b)), #[])
  | .join j ps _ scope =>
    token 102
    let saved ← get
    let j ← bindJoin j
    let scope ← code scope
    modify fun s => { s with vars := saved.vars, joins := saved.joins }
    let ps' ← bindVars ps
    return (.join j ps' hole scope, (ps.zip ps').toArray)
  | .loop n i st init body _ =>
    token 103
    let n ← expr true n
    let init ← exprs init
    let saved ← get
    let i ← bindVar i
    let st' ← bindVars st
    let body ← code body
    modify fun s => { s with vars := saved.vars, joins := saved.joins }
    (st.zip st').forM fun (v, n) => bindAs v n
    return (.loop n i st' init body hole, (st.zip st').toArray)
  | s =>
    -- A step: the hole binds nothing and is renamed as code.
    let renamed ← code s
    let names ← get
    let bound := (binds s).map fun v => (v, names.vars[v]?.getD 0)
    return (renamed, bound.toArray)

/-- The statements of a run numbered from `base` and `joinBase`, and the
names after them. -/
def numberRun (stmts : Array Code) (base joinBase : Nat) (blank := false)
    (marks : Array (Option Nat) := #[]) (first := 0) : Array Numbered × Namer := Id.run do
  let mut names : Namer := { next := base, nextJoin := joinBase, blank, marks, first }
  let mut out : Array Numbered := #[]
  for s in stmts do
    let keyStart := names.key.size
    let captureStart := names.captures.size
    let constantStart := names.constants.size
    let ((renamed, bound), after) := (statement s).run names
    names := after
    out := out.push
      { code := renamed, key := names.key.extract keyStart names.key.size
        captures := names.captures.extract captureStart names.captures.size, binds := bound
        constants := names.constants.extract constantStart names.constants.size }
  return (out, names)

/-! ## A round -/

/-- Where a run starts: its spine and the statements before it there. -/
structure Site where
  spine : Nat
  offset : Nat
  deriving BEq, Hashable, Inhabited, Repr

/-- A run to make a procedure of: its places, how many statements it has,
its statements numbered at each place, its results by number and what the
objective gains by it. -/
structure Choice where
  places : Array Site
  count : Nat
  copies : Array (Array Numbered)
  results : Array Nat
  gain : Int
  deriving Inhabited

/-- The procedures of a program, each declared around those after it, and
the code they are declared for. -/
structure Forest where
  procs : Array (Proc × List Var × Code) := #[]
  main : Code
  deriving Inhabited

/-- A program's procedures peeled from its top. -/
def peel : Code → Array (Proc × List Var × Code) → Forest
  | .proc p ps body scope, acc => peel scope (acc.push (p, ps, body))
  | main, acc => { procs := acc, main }

def Forest.code (f : Forest) : Code :=
  f.procs.foldr (fun (p, ps, body) rest => .proc p ps body rest) f.main

/-- What a round knows of the program. -/
structure Round where
  prices : Prices
  spines : Array Spine
  /-- The root spine of each procedure's body, in order, then of the code
  they are declared for. -/
  roots : Array Nat
  names : Array Proc
  /-- Above every variable and join point of the program. -/
  base : Nat
  joinBase : Nat
  /-- How often an execution passes each spine, a loop's body counted at
  each turn and a procedure's at each call. -/
  heats : Array Nat
  /-- The roots of the procedures each spine's statements invoke. -/
  calls : Array (Array Nat)
  /-- The spines, each after those inside it and those it invokes. -/
  inward : Array Nat
  /-- The place of each spine in `inward`. -/
  rank : Array Nat
  /-- For the root of each procedure, the spines that invoke it, once for
  each invocation. -/
  callers : Array (Array Nat)

namespace Round

def stmtAt (r : Round) (spine k : Nat) : Code := r.spines[spine]!.stmts[k]!

/-- The statements of a run. -/
def runAt (r : Round) (site : Site) (count : Nat) : Array Code :=
  r.spines[site.spine]!.stmts.extract site.offset (site.offset + count)

/-- The statements of a run, numbered. -/
def numberedAt (r : Round) (site : Site) (count : Nat) : Array Numbered :=
  (numberRun (r.runAt site count) r.base r.joinBase).1

/-- The units of a run. -/
def weightOf (r : Round) (site : Site) (count : Nat) : Nat :=
  let before := r.spines[site.spine]!.before
  before[site.offset + count]! - before[site.offset]!

/-- The turns a statement makes its code inside run, for the executions of
a place: a loop's body runs at each turn, a join point's scope once, and a
rejecting arm's gas does not count. -/
def held (s : Code) : Nat :=
  match s with
  | .loop .. => loopTurns
  | .join .. => 1
  | _ => 0

/-- How many of the places an execution passes at most, each counted as
often as its weight: places in arms that exclude each other count once, one
in a loop at each turn, and one in a procedure once for each call that the
path makes. -/
def executionsBy (r : Round) (places : Array (Site × Nat)) : Nat := Id.run do
  -- Only the spines of the places count, with those around them and, from
  -- a procedure's root, those that invoke it: each after those it holds.
  let mut own : HashMap Nat Nat := {}
  let mut todo : Array Nat := #[]
  for (site, weight) in places do
    own := own.insert site.spine (own.getD site.spine 0 + weight)
    todo := todo.push site.spine
  let mut seen : HashSet Nat := {}
  let mut affected : Array Nat := #[]
  for _ in [0:r.spines.size + places.size + r.callers.foldl (· + ·.size) 0] do
    let some s := todo.back? | break
    todo := todo.pop
    if seen.contains s then continue
    seen := seen.insert s
    affected := affected.push s
    match r.spines[s]!.parent with
    | some (p, _) => todo := todo.push p
    | none => todo := todo ++ r.callers[s]!
  let mut sums : HashMap Nat Nat := {}
  let mut ends : HashMap Nat Nat := {}
  let mut total := 0
  for s in affected.qsort (r.rank[·]! < r.rank[·]!) do
    let n := own.getD s 0 + sums.getD s 0 + ends.getD s 0
    match r.spines[s]!.parent with
    | some (p, k) =>
      match r.spines[p]!.stmts[k]? with
      | some stmt => sums := sums.insert p (sums.getD p 0 + held stmt * n)
      | none => ends := ends.insert p (max (ends.getD p 0) n)
    | none =>
      for c in r.callers[s]! do sums := sums.insert c (sums.getD c 0 + n)
      if s == r.roots.back! then total := n
  return total

def executions (r : Round) (places : Array Site) : Nat := r.executionsBy (places.map (·, 1))

/-- Whether a statement is a check that fuses with a check after it, past
bindings. -/
def fusing (s : Code) : Bool :=
  match s with
  | .branch _ a b => a.quiet || b.quiet
  | _ => false

/-- How many runs of checks a run at a site cuts, each of which then costs
a check more: one when a check before the place and the run's first check,
bindings between, would fuse, and one when its last check and a check after
it would. -/
def cuts (r : Round) (site : Site) (count : Nat) : Nat :=
  let stmts := r.spines[site.spine]!.stmts
  -- Whether the first statement that is not a binding, of the `n` from
  -- `start` down or up, is a check.
  let past (start n : Nat) (down : Bool) : Bool := Id.run do
    for j in [0:n] do
      match stmts[if down then start - j else start + j]! with
      | .let_ .. => pure ()
      | s => return fusing s
    return false
  let finish := site.offset + count
  let front := site.offset > 0 && past (site.offset - 1) site.offset true &&
    past site.offset count false
  let back := count > 0 && past (finish - 1) count true &&
    past finish (stmts.size - finish) false
  front.toNat + back.toNat

/-- The spines in an inner code, and their ancestors: by spine, the spine
around it and where. -/
def ancestors (r : Round) (s : Nat) : List (Nat × Nat) := Id.run do
  let mut out := []
  let mut here := s
  for _ in [0:r.spines.size] do
    match r.spines[here]!.parent with
    | some (p, k) =>
      out := (p, k) :: out
      here := p
    | none => break
  return out

/-- Whether a run at a site holds a spine inside its statements. -/
def under (r : Round) (site : Site) (count : Nat) (inner : Nat) : Bool :=
  (r.ancestors inner).any fun (p, k) =>
    p == site.spine && site.offset ≤ k && k < site.offset + count

/-- Whether two runs overlap, or one holds the other's spine. -/
def clash (r : Round) (a : Site) (countA : Nat) (b : Site) (countB : Nat) : Bool :=
  (a.spine == b.spine && a.offset < b.offset + countB && b.offset < a.offset + countA) ||
    r.under a countA b.spine || r.under b countB a.spine

/-- The variables a run binds that the code after it at its site reads,
for each length, by number. -/
def resultsAt (r : Round) (site : Site) (run : Array Numbered) : Array (Array Nat) := Id.run do
  let live := r.spines[site.spine]!.live
  -- A variable the code after a statement does not read, the code after a
  -- later one reads only if a statement between binds it again: those read
  -- are kept from one length to the next.
  let mut current : Array (Var × Nat) := #[]
  let mut out := #[]
  for h : i in [0:run.size] do
    let after := live[site.offset + i + 1]!
    let bound := run[i].binds
    let mut next := current.filter fun (v, _) => after.contains v && !bound.any (·.1 == v)
    for (v, n) in bound do
      if after.contains v then next := (next.filter (·.1 != v)).push (v, n)
    current := next
    out := out.push (current.map (·.2))
  return out

/-- Whether the places of a literal do not all have the same. -/
def varies (column : Array U256) : Bool :=
  match column[0]? with
  | some first => column.any (· != first)
  | none => false

/-- The literal parameters of the places of a procedure: for each literal of
a run, in order, the parameter that takes it when the places differ there;
and for each place the literals it passes.  Places that differ alike at two
literals pass one word for both. -/
def abstracted (copies : Array (Array Numbered)) : Array (Option Nat) × Array (Array U256) :=
  Id.run do
  let some first := copies[0]? | return (#[], #[])
  let mut parameters : Array (Array U256) := #[]
  let mut marks : Array (Option Nat) := #[]
  for h : i in [0:first.size] do
    for j in [0:first[i].constants.size] do
      let column := copies.map fun run => run[i]!.constants[j]!
      if varies column then
        match parameters.findIdx? (· == column) with
        | some p => marks := marks.push (some p)
        | none =>
          marks := marks.push (some parameters.size)
          parameters := parameters.push column
      else marks := marks.push none
  return (marks, copies.mapIdx fun m _ => parameters.map (·[m]!))

/-- The key of the code from a place to every halt, when it reads nothing
from before the place and every path from it halts. -/
def tailKey (r : Round) (site : Site) : Option (Array Nat) :=
  let spine := r.spines[site.spine]!
  if !closed false [] true spine.stop then none
  else
    let (_, names) := numberRun (spine.stmts.extract site.offset spine.stmts.size) r.base
      r.joinBase
    let (_, after) := (code spine.stop).run names
    if after.captures.isEmpty then some after.key else none

/-- Whether the code from each place to its halts is the same and reads
nothing from before: the assembly emits it alike and merges it, so a
procedure in it saves nothing. -/
def tailsAlike (r : Round) (members : Array (Site × Array Numbered)) : Bool :=
  let keys := members.map (r.tailKey ·.1)
  keys[0]?.join.isSome && keys.all (· == keys[0]!)

/-- The best length of a run that places share, if any pays for its calls,
with the results of each place by length (`resultsAt`). -/
def priced (r : Round) (members : Array (Site × Array Numbered))
    (resultsOf : Site → Array (Array Nat)) : Option Choice := Id.run do
  let some (anchor, reference) := members[0]? | return none
  let sites := members.map (·.1)
  let count := reference.size
  let p := r.prices
  let sitesCount : Int := sites.size
  let executions : Int := r.executions sites
  let resultsOf := sites.map resultsOf
  let mut columns : Array (Array U256) := #[]
  let mut captured := 0
  let mut found : Option Choice := none
  for i in [0:count] do
    for j in [0:reference[i]!.constants.size] do
      let column := members.map fun (_, run) => run[i]!.constants[j]!
      if varies column && !columns.contains column then columns := columns.push column
    captured := captured + reference[i]!.captures.size
    let weight := r.weightOf anchor (i + 1)
    let parameters := columns.size
    if weight < 8 || captured + parameters ≥ p.reach then continue
    let bytes := bytesPerUnit * weight
    -- Each captured word costs a move, each literal a push at the site.
    let siteBytes := p.callBytes + p.moves + captured + (1 + bytesPerUnit) * parameters
    let cut := sites.map fun site => (site, r.cuts site (i + 1))
    let cutCount : Int := cut.foldl (· + ·.2) 0
    let cutExecutions : Int := if cutCount == 0 then 0 else r.executionsBy cut
    let saved := (sitesCount - 1) * bytes - sitesCount * siteBytes - p.unfusedBytes * cutCount -
      4 - margin
    let callGas : Int := p.callGas + p.moveGas * captured + p.pushGas * parameters
    let beforeResults :=
      p.deposit * saved - p.runs * (executions * callGas + p.unfusedGas * cutExecutions)
    let perResult := p.deposit * (sitesCount + 1) + p.moveGas * p.runs * executions
    unless p.runs < 0 || p.deposit < 0 || saved > 0 do continue
    unless perResult < 0 || beforeResults > 0 do continue
    let results := (resultsOf.foldl (fun acc rs => rs[i]!.foldl (fun a n =>
      if a.contains n then a else a.push n) acc) #[]).qsort (· < ·)
    let gain := beforeResults - perResult * results.size
    if results.size ≥ p.reach || gain ≤ 0 then continue
    if found.all (·.gain < gain) then
      found := some
        { places := sites, count := i + 1, copies := members.map (·.2.extract 0 (i + 1))
          results, gain }
  -- Checked last: it numbers the code after each place.
  if found.isSome && r.tailsAlike members then return none
  return found

/-- The distinct values of an array, in order. -/
def distinct [BEq α] (xs : Array α) : Array α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) #[]

/-- The runs that places share from their first statements, each at the
length the objective prefers: for each length some places share, with the
places up to each heat, the coolest alone first, so that a place in a loop
does not keep the others from sharing, and with those of the places that
have the same literals; then those of the places that share nothing with
the first.  With them, the statements judged: as far as two places stay the
same run, and no further, as what follows may be a run of its own. -/
partial def best (r : Round) (depth : Nat) (places : Array Site) :
    Array Choice × Array (Site × Nat) := Id.run do
  let some first := places[0]? | return (#[], #[])
  let reference := r.numberedAt first depth
  let shared (run : Array Numbered) : Nat := Id.run do
    let mut n := 0
    for i in [0:min run.size reference.size] do
      if run[i]!.key == reference[i]!.key then n := i + 1 else break
    return n
  let extents := #[(first, reference, reference.size)] ++ (places.extract 1 places.size).map
    fun site => let run := r.numberedAt site depth; (site, run, shared run)
  let results : HashMap Site (Array (Array Nat)) :=
    extents.foldl (fun m (site, run, _) => m.insert site (r.resultsAt site run)) {}
  let reaches := extents.map (·.2.2)
  let others := (extents.filter (·.2.2 == 0)).map (·.1)
  let sorted := reaches.qsort (· > ·)
  let judged := sorted[1]?.getD 0
  let (more, moreJudged) := if others.size ≥ 2 then best r depth others else (#[], #[])
  let mut choices : Array Choice := #[]
  for extent in distinct (reaches.filter (· ≥ 1)) do
    let members := (extents.filter (·.2.2 ≥ extent)).map fun (site, run, _) =>
      (site, run.extract 0 extent)
    let heat (m : Site × Array Numbered) : Nat := r.heats[m.1.spine]!
    for limit in distinct ((members.map heat).qsort (· < ·)) do
      let cool := members.filter (heat · ≤ limit)
      let classes := distinct (cool.map fun (_, run) => run.map (·.constants))
      let alike := if classes.size ≤ 1 then #[] else classes.map fun c =>
        cool.filter fun (_, run) => run.map (·.constants) == c
      for group in #[cool] ++ alike do
        if group.size ≥ 2 then
          if let some c := r.priced group (results.getD · #[]) then choices := choices.push c
  let judgedAt := if judged = 0 then #[] else
    (extents.filter (·.2.2 ≥ judged)).map fun (site, _, _) => (site, judged)
  return (choices ++ more, judgedAt ++ moreJudged)

/-- The groups of places whose runs start with statements of the same
shapes, each as long as they stay together: how many statements, the
places, none overlapping another, and the bound on what they save. -/
def groups (r : Round) : Array (Int × Nat × Array Site) := Id.run do
  let mut table : HashMap (Array Nat) Nat := {}
  let mut shapes : Array (Array Nat) := #[]
  for spine in r.spines do
    let mut row := #[]
    for s in spine.stmts do
      let key := ((numberRun #[s] 0 0 (blank := true)).1)[0]!.key
      match table[key]? with
      | some n => row := row.push n
      | none =>
        row := row.push table.size
        table := table.insert key table.size
    shapes := shapes.push row
  let shapeAt (site : Site) (d : Nat) : Option Nat := shapes[site.spine]![site.offset + d]?
  -- Refines groups by the shape of their next statement.
  let split (sites : Array Site) (d : Nat) : Array (Array Site) × Bool := Id.run do
    let mut parts : HashMap Nat (Array Site) := {}
    let mut order : Array Nat := #[]
    let mut ended := false
    for site in sites do
      match shapeAt site d with
      | some n =>
        if !parts.contains n then order := order.push n
        parts := parts.insert n ((parts.getD n #[]).push site)
      | none => ended := true
    return (order.map (parts.getD · #[]), ended)
  let mut start : HashMap Nat (Array Site) := {}
  let mut order : Array Nat := #[]
  for h : s in [0:shapes.size] do
    for h' : k in [0:shapes[s].size] do
      let n := shapes[s][k]
      if !start.contains n then order := order.push n
      start := start.insert n ((start.getD n #[]).push ⟨s, k⟩)
  let mut todo : List (Nat × Array Site) :=
    (order.map fun n => (1, start.getD n #[])).toList.filter (·.2.size ≥ 2)
  let mut out : Array (Int × Nat × Array Site) := #[]
  let fuel := shapes.foldl (· + ·.size) 0
  for _ in [0:fuel * fuel + 1] do
    match todo with
    | [] => break
    | (d, sites) :: rest =>
      todo := rest
      let (parts, ended) := split sites d
      if !ended && parts.size == 1 then
        todo := (d + 1, sites) :: todo
        continue
      -- The places of the group, those that overlap an earlier one left out.
      let mut kept : Array Site := #[]
      for site in sites do
        if kept.all fun k => k.spine != site.spine || k.offset + d ≤ site.offset then
          kept := kept.push site
      if kept.size ≥ 2 then
        let bound := r.prices.deposit * (kept.size - 1 : Nat) * bytesPerUnit *
          r.weightOf kept[0]! d
        if bound > 0 then out := out.push (bound, d, kept)
      todo := (parts.filter (·.size ≥ 2)).toList.map (d + 1, ·) ++ todo
  return (out.toList.mergeSort fun a b => a.1 ≥ b.1).toArray

/-- Whether runs of a length at a site lie in statements judged before. -/
def within (tried : HashMap Nat (Array (Nat × Nat))) (depth : Nat) (site : Site) : Bool :=
  (tried.getD site.spine #[]).any fun (a, b) => a ≤ site.offset && site.offset + depth ≤ b

/-- The runs worth their calls: groups from the largest bound down, until no
group can reach a quarter of the best gain, skipping those inside runs
judged. -/
def options (r : Round) (bounded : Array (Int × Nat × Array Site)) : Array Choice := Id.run do
  let mut bestGain : Int := 0
  let mut tried : HashMap Nat (Array (Nat × Nat)) := {}
  let mut out : Array Choice := #[]
  for (bound, depth, places) in bounded do
    if r.prices.runs ≥ 0 && 4 * bound < bestGain then break
    if places.all (within tried depth) then continue
    let (found, judged) := r.best depth places
    for (site, count) in judged do
      tried := tried.insert site.spine
        ((tried.getD site.spine #[]).push (site.offset, site.offset + count))
    bestGain := found.foldl (fun g c => max g c.gain) bestGain
    out := out ++ found
  return out

/-- The runs a round takes: those within a quarter of the best gain, the
most profitable first, each where no run taken before lies, around it or
inside one of its statements. -/
def chosen (r : Round) : Array Choice := Id.run do
  let ranked := ((r.options r.groups).toList.mergeSort fun a b => a.gain ≥ b.gain).toArray
  let some top := ranked[0]? | return #[]
  let mut taken : Array Choice := #[]
  for c in ranked do
    if 4 * c.gain < top.gain then break
    let clashes := c.places.any fun site => taken.any fun t =>
      t.places.any fun other => r.clash site c.count other t.count
    if !clashes then taken := taken.push c
  return taken

end Round

/-- The round of a program's procedures and code. -/
def Round.of (prices : Prices) (f : Forest) (b : Bounds) : Round := Id.run do
  let (roots, spines) := Id.run <| (do
      let mut roots := #[]
      for (_, _, body) in f.procs do roots := roots.push (← grow body none)
      roots := roots.push (← grow f.main none)
      return roots : StateM (Array Spine) (Array Nat)).run #[]
  let names := f.procs.map (·.1)
  let rootOf (p : Proc) : Option Nat := (names.findIdx? (· == p)).map (roots[·]!)
  let calls := spines.map fun spine => spine.stmts.filterMap fun s =>
    match s with
    | .invoke p .. => rootOf p
    | _ => none
  -- Each tree's spines are numbered from its root on: each after those it
  -- holds, the trees of the procedures it invokes first.
  let mut inward := #[]
  for h : t in [0:roots.size] do
    let stop := roots[t + 1]?.getD spines.size
    for j in [0:stop - roots[t]] do inward := inward.push (stop - 1 - j)
  -- How often each spine runs: the code's root once, a procedure's as
  -- often as the spines that invoke it, a loop's body at each turn.
  let mut heats := Array.replicate spines.size 0
  for j in [0:roots.size] do
    let t := roots.size - 1 - j
    let start := roots[t]!
    let stop := roots[t + 1]?.getD spines.size
    for s in [start:stop] do
      let heat := match spines[s]!.parent with
        | some (p, k) =>
          let turns := match spines[p]!.stmts[k]? with
            | some (.loop ..) => loopTurns
            | _ => 1
          turns * heats[p]!
        | none =>
          if t + 1 == roots.size then 1
          else
            (List.range spines.size).foldl (fun n c =>
              n + heats[c]! * (calls[c]!.filter (· == s)).size) 0
      heats := heats.set! s heat
  let mut rank := Array.replicate spines.size 0
  for h : i in [0:inward.size] do rank := rank.set! inward[i] i
  let mut callers := Array.replicate spines.size #[]
  for h : s in [0:calls.size] do
    for root in calls[s] do callers := callers.modify root (·.push s)
  return { prices, spines, roots, names, base := b.var, joinBase := b.join, heats, calls, inward,
           rank, callers }

/-- The program with the runs of one round made procedures, or none when no
run pays for its calls. -/
def once (prices : Prices) (f : Forest) : Option Forest := Id.run do
  let b := f.procs.foldl (fun b (p, ps, body) =>
    bounds { b with proc := max b.proc (p + 1), var := ps.foldl (fun m v => max m (v + 1)) b.var }
      body) (bounds {} f.main)
  let r := Round.of prices f b
  let chosen := r.chosen
  if chosen.isEmpty then return none
  let mut made := false
  let mut procs := f.procs
  let mut cuts : HashMap Nat (Array (Nat × Nat × Code)) := {}
  let mut next := b.proc
  for c in chosen do
    let (marks, values) := Round.abstracted c.copies
    let some anchor := c.places[0]? | continue
    let stmts := r.runAt anchor c.count
    let first := (numberRun stmts r.base r.joinBase).2.next
    let renamed := (numberRun stmts r.base r.joinBase (marks := marks) (first := first)).1
    let some copy := c.copies[0]? | continue
    let parameters := (List.range (values[0]?.map (·.size) |>.getD 0)).map (first + ·)
    let params := (copy.toList.flatMap fun n => n.captures.toList.map (·.2)) ++ parameters
    let body := renamed.foldr (fun n rest => plug n.code rest) (.yield (c.results.toList.map .var))
    -- The words the body pops at each call, when the compiler tells them.
    if let some n := prices.left (procs.map fun (p, ps, _) => (p, ps.length)) params
        c.results.size body then
      if c.gain ≤ prices.runs * r.executions c.places * prices.popGas * n then continue
    let name := next
    next := next + 1
    made := true
    for h : m in [0:c.places.size] do
      let site := c.places[m]
      let run := c.copies[m]!
      let args := (run.toList.flatMap fun n => n.captures.toList.map (.var ·.1)) ++
        (values[m]!.toList.map .lit)
      let originals : HashMap Nat Var :=
        run.foldl (fun t n => n.binds.foldl (fun t (v, k) => t.insert k v) t) {}
      let outs := c.results.toList.map (originals.getD · 0)
      cuts := cuts.insert site.spine
        ((cuts.getD site.spine #[]).push (site.offset, c.count, .invoke name args outs hole))
    -- Declared around the procedures it is invoked in, inside those it invokes.
    let callees := invoked #[] body
    let at_ := procs.foldl (init := (0, 0)) (fun (i, at_) (p, _, _) =>
      (i + 1, if callees.contains p then i + 1 else at_)) |>.2
    procs := procs.insertIdxIfInBounds at_ (name, params, body)
  if !made then return none
  -- The bodies and the code with their runs replaced.
  let names := f.procs.map (·.1)
  procs := procs.map fun (p, ps, body) =>
    match names.findIdx? (· == p) with
    | some i => (p, ps, fell r.spines cuts r.roots[i]!)
    | none => (p, ps, body)
  return some { procs, main := fell r.spines cuts r.roots.back! }

/-- The code with its repeated runs of statements made procedures, where the
prices prefer the bytes saved to the gas of the calls; not proved. -/
def search (code : Code) (prices : Prices := {}) : Code := Id.run do
  let mut forest := peel code #[]
  if declares forest.main || forest.procs.any (declares ·.2.2) then
    return code
  for _ in [0:maximumRounds] do
    match once prices forest with
    | some next => forest := next
    | none => break
  return forest.code

end Outline

namespace Code

/-- The code with its repeated runs of statements made procedures
(`Outline.search`) when `Outline.valid` accepts them, else the code. -/
def share (code : Code) (prices : Outline.Prices := {}) : Code :=
  let candidate := Outline.search code prices
  if Outline.valid code candidate then candidate else code

end Code

end Omegyu.Ir
