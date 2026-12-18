import Std.Data.TreeMap
import Omegyu.Compile.Emit
import Omegyu.Compile.Emit.Table
import Omegyu.Evm.Asm.Semantics

/-!
# Checking emitted code

`Emit` chooses where each word lives by heuristics that no proof covers:
which variable is taken from the stack and which copied, how operands are
ordered, which variables are kept in memory, how a procedure gathers its
results.  `check` validates what it returns instead: a walk of the
intermediate code beside the assembly, run symbolically, whose soundness
is the emitter's theorem (`Sound` in `Omegyu/Compile/Emit/Spec.lean`).

The walk keeps what the assembly's stack holds, word by word, as nodes of
a table (`Table`), and what each variable of the intermediate code is, as
a node too.  A binding of the intermediate code only names a node.  An
effect, a load or store, a call, an event, makes the assembly run up to
its next effect: operations of the stack and of arithmetic add nodes, and
stores and loads at a literal offset among the emitter's cells keep the
words they hold.  That effect must be the intermediate code's, on the same
nodes.  So nothing depends on where the emitter put a variable, only on
the words the assembly computes.

The emitter's cells are the word at `frame`, which counts the bytes
allocated, and the cells after it below `heapBase`, which hold variables
kept off the stack.  The counter is known as a node, and so is the heap of
the intermediate code, as its distance from `heapBase`; an allocation
adds to the latter, and wherever the two must agree they are the same
node.

Code that several paths reach is checked once.  A join point's label is
checked after its scope, from the words, cells and heap that every jump
to it agrees on and that existed where it was declared; the rest are new
atoms.  A loop's head is checked from the words under its index and state
at its entry, the cells too, and every end of a turn must agree with them;
when an end of a turn changed a cell, the body is checked once more without
it.  A procedure's body is checked once, at the entry the certificate
gives, from its parameters and where it returns; an invocation then takes
its arguments and where to return, and goes on with new atoms for the
results, every cell forgotten.

The certificate (`Certificate`) is what the walk cannot find alone: the
cells' bounds, the size of the runtime code a constructor returns, and for
each procedure emitted its entry, the number of its results, and whether
it is entered only before any allocation.  It is not trusted: a wrong one
makes the check fail.
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu.Evm

deriving instance BEq for Omegyu.Ir.Code

/-- A value of the stack: a word of the table, a label, or where the
procedure under way returns. -/
inductive Entry where
  | word (n : Nat)
  | label (l : Label)
  | back
  deriving DecidableEq, Repr, Inhabited

def Entry.isWord : Entry → Bool
  | .word _ => true
  | _ => false

/-- The words entries are, unless one is not a word. -/
def words : List Entry → Option (List Nat)
  | [] => some []
  | .word n :: rest => (words rest).map (n :: ·)
  | _ :: _ => none

/-- What the certificate says of a procedure's body emitted. -/
structure ProcCert where
  entry : Label
  params : List Ir.Var
  code : Ir.Code
  results : Nat
  /-- Whether it is entered only where nothing has been allocated. -/
  fresh : Bool
  /-- The first cell it and what it invokes may write. -/
  floor : Nat

/-- What the walk is told: the cells' bounds, the size of the runtime code
that creation code returns, and the procedures emitted. -/
structure Certificate where
  /-- The cell that counts the bytes allocated. -/
  frame : Nat
  /-- Where allocated memory starts, past the cells of variables. -/
  heapBase : Nat
  runtimeSize : Nat
  bodies : List ProcCert := []

/-- The assembly checked: its atoms, where each label is defined, and the
certificate. -/
structure Prog where
  atoms : Array Atom
  targets : Std.HashMap Label Nat
  cert : Certificate

namespace Prog

def of (code : Array Instr) (cert : Certificate) : Prog :=
  let atoms := (code.toList.flatMap Instr.atoms).toArray
  let targets := atoms.zipIdx.foldl (init := {}) fun t (a, i) =>
    match a with
    | .label l => if t.contains l then t else t.insert l i
    | _ => t
  { atoms, targets, cert }

/-- The atom that defines a label, checked to. -/
def target (p : Prog) (l : Label) : Option Nat :=
  match p.targets[l]? with
  | some i => if p.atoms[i]? == some (.label l) then some i else none
  | none => none

/-- Whether each label is defined once: at the atom `target` finds. -/
def distinct (p : Prog) : Bool :=
  p.atoms.zipIdx.all fun (a, i) =>
    match a with
    | .label l => p.target l == some i
    | _ => true

/-- Whether an offset is one of the cells of variables. -/
def cell (p : Prog) (o : Nat) : Bool :=
  p.cert.frame + 32 ≤ o && o + 32 ≤ p.cert.heapBase && (o - p.cert.frame) % 32 == 0

/-- The most atoms a stretch of code runs. -/
def fuel (p : Prog) : Nat := p.atoms.size + 1

end Prog

/-- What the walk knows at an atom of the assembly. -/
structure Sym where
  table : Table
  /-- The words of the stack the code owns, the top first. -/
  stack : List Entry
  /-- The cells of variables known, with what they hold. -/
  cells : List (Nat × Nat) := []
  /-- What the cell at `frame` holds. -/
  counter : Nat
  /-- The heap of the intermediate code, less `heapBase`. -/
  heap : Nat
  /-- The node of each variable in scope. -/
  vars : Std.TreeMap Ir.Var Nat := {}
  pc : Nat
  /-- The first cell the code may write: in a procedure's body, past those
  of every invoker. -/
  floor : Nat := 0

namespace Sym

def node (S : Sym) (f : Table → Table × Nat) : Sym × Nat :=
  let (t, n) := f S.table
  ({ S with table := t }, n)

def lit (S : Sym) (w : U256) : Sym × Nat := S.node (·.lit w)

def op (S : Sym) (o : Op) (args : List Nat) : Sym × Nat := S.node (·.op o args)

def atom (S : Sym) : Sym × Nat := S.node Table.atom

def atoms (S : Sym) (k : Nat) : Sym × List Nat :=
  let (t, as) := S.table.atoms k
  ({ S with table := t }, as)

def push (S : Sym) (e : Entry) : Sym := { S with stack := e :: S.stack }

/-- The variables bound to nodes, in order, as `Ir.Vars.bind` binds. -/
def bindAll (S : Sym) (vs : List Ir.Var) (ns : List Nat) : Sym :=
  { S with vars := (vs.zip ns).foldl (fun m (v, n) => m.insert v n) S.vars }

def bind (S : Sym) (v : Ir.Var) (n : Nat) : Sym := { S with vars := S.vars.insert v n }

end Sym

/-! ## Expressions -/

/-- The instruction that reads a fact of the call. -/
def envOp : Ir.Env → Op
  | .address => .address | .caller => .caller | .origin => .origin
  | .callvalue => .callvalue | .calldatasize => .calldatasize | .timestamp => .timestamp
  | .number => .number | .chainid => .chainid | .codesize => .codesize
  | .coinbase => .coinbase | .prevrandao => .prevrandao | .gaslimit => .gaslimit
  | .basefee => .basefee | .blobbasefee => .blobbasefee | .gasprice => .gasprice
  | .codeEnd => .codesize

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

/-- The node of an expression; `runtimeSize` is what the end of the code
is short of where the constructor's arguments start. -/
def num (runtimeSize : Nat) (S : Sym) : Ir.Expr → Except String (Sym × Nat)
  | .lit w => pure (S.lit w)
  | .var v =>
    match S.vars.get? v with
    | some n => pure (S, n)
    | none => throw s!"the variable {v} is read out of its scope"
  | .env .codeEnd => pure (S.node (·.add (.codeEnd runtimeSize)))
  | .env e => pure (S.op (envOp e) [])
  | .input source x => do
    let (S, a) ← num runtimeSize S x
    pure (S.op (inputOp source) [a])
  | .un o x => do
    let (S, a) ← num runtimeSize S x
    pure (S.op (op1 o) [a])
  | .bin o x y => do
    let (S, a) ← num runtimeSize S x
    let (S, b) ← num runtimeSize S y
    pure (S.op (op2 o) [a, b])
  | .tern o x y z => do
    let (S, a) ← num runtimeSize S x
    let (S, b) ← num runtimeSize S y
    let (S, c) ← num runtimeSize S z
    pure (S.op (op3 o) [a, b, c])

def nums (runtimeSize : Nat) (S : Sym) : List Ir.Expr → Except String (Sym × List Nat)
  | [] => pure (S, [])
  | e :: es => do
    let (S, n) ← num runtimeSize S e
    let (S, ns) ← nums runtimeSize S es
    pure (S, n :: ns)

/-! ## Running assembly -/

/-- An atom run symbolically: the walk goes on, or stops at an atom it
matches, or the code is wrong. -/
inductive Moved where
  | next (S : Sym)
  | stop
  | wrong (why : String)

/-- How `internal` runs an operation: a push, a move of the stack, a load
or a store that may be of the emitter's words, a pure operation, or not. -/
inductive Handling where
  | push (v : U256)
  | move
  | load
  | store
  | pure
  | other

def handling : Op → Handling
  | .push _ v => .push v
  | .pop | .dup _ | .swap _ => .move
  | .mload => .load
  | .mstore => .store
  | o => if pureOp o then .pure else .other

/-- An `MLOAD` of the counter or of a cell, the word known or new. -/
def loadCell (p : Prog) (S : Sym) : Option Sym :=
  match S.stack with
  | .word a :: rest =>
    match S.table.literal? a with
    | some w =>
      if w.toNat = p.cert.frame then some { S with stack := .word S.counter :: rest }
      else if p.cell w.toNat then
        match S.cells.lookup w.toNat with
        | some n => some { S with stack := .word n :: rest }
        | none =>
          let (S, n) := S.atom
          some { S with stack := .word n :: rest }
      else none
    | none => none
  | _ => none

/-- An `MSTORE` to the counter or to a cell. -/
def storeCell (p : Prog) (S : Sym) : Option Sym :=
  match S.stack with
  | .word a :: .word v :: rest =>
    match S.table.literal? a with
    | some w =>
      if w.toNat = p.cert.frame then some { S with stack := rest, counter := v }
      else if p.cell w.toNat && S.floor ≤ w.toNat then
        some { S with stack := rest, cells := (w.toNat, v) :: S.cells.filter (·.1 != w.toNat) }
      else none
    | none => none
  | _ => none

/-- Runs the atom at the counter if it only computes, moves the stack,
pushes a position or touches the emitter's cells. -/
def internal (p : Prog) (S : Sym) : Moved :=
  let next (S : Sym) : Moved := .next { S with pc := S.pc + 1 }
  match p.atoms[S.pc]? with
  | none => .wrong s!"the code runs past its end at {S.pc}"
  | some (.label _) => .stop
  | some (.pushLabel l) => next (S.push (.label l))
  | some (.pushEnd e) =>
    let (S, n) := S.node (·.add (.codeEnd e))
    next (S.push (.word n))
  | some (.op o) =>
    match handling o with
    | .push v =>
      let (S, n) := S.lit v
      next (S.push (.word n))
    | .move =>
      match o.move S.stack with
      | some stack => next { S with stack }
      | none => .wrong s!"a move of the stack at {S.pc} reaches below what the code holds"
    | .load =>
      match loadCell p S with
      | some S => next S
      | none => .stop
    | .store =>
      match storeCell p S with
      | some S => next S
      | none => .stop
    | .pure =>
      match operands? o.takes S.stack with
      | some (args, rest) =>
        match words args with
        | some ns =>
          let (S, n) := S.op o ns
          next { S with stack := .word n :: rest }
        | none => .wrong s!"{repr o} at {S.pc} computes with a label"
      | none => .wrong s!"{repr o} at {S.pc} reaches below what the code holds"
    | .other => .stop

/-- Runs atoms that `internal` runs, up to one it stops at; past labels
unless `labels`. -/
def advance (p : Prog) (labels : Bool) : Nat → Sym → Except String Sym
  | 0, S => throw s!"the code at {S.pc} runs too long"
  | fuel + 1, S =>
    match internal p S with
    | .next S => advance p labels fuel S
    | .wrong why => throw why
    | .stop =>
      match p.atoms[S.pc]? with
      | some (.label _) =>
        if labels then pure S else advance p labels fuel { S with pc := S.pc + 1 }
      | _ => pure S

/-- The jump at the counter to a label on top of the stack, taken. -/
def follow (p : Prog) (S : Sym) : Option Sym :=
  match p.atoms[S.pc]?, S.stack with
  | some (.op .jump), .label l :: rest =>
    (p.target l).map fun t => { S with stack := rest, pc := t }
  | _, _ => none

/-- Runs atoms as `advance` does, following jumps to labels. -/
def settle (p : Prog) : Nat → Sym → Except String Sym
  | 0, S => throw s!"the code at {S.pc} jumps too long"
  | fuel + 1, S => do
    let S ← advance p false p.fuel S
    match follow p S with
    | some S => settle p fuel S
    | none => pure S

/-- The operands of the operation `o` at the counter, taken, and the counter
past it. -/
def operation (p : Prog) (S : Sym) (o : Op) : Except String (List Nat × Sym) := do
  unless p.atoms[S.pc]? == some (.op o) do
    throw s!"{repr o} expected at {S.pc}, found {repr p.atoms[S.pc]?}"
  let some (args, rest) := operands? o.takes S.stack
    | throw s!"{repr o} at {S.pc} reaches below what the code holds"
  let some ns := words args | throw s!"{repr o} at {S.pc} takes a label"
  return (ns, { S with stack := rest, pc := S.pc + 1 })

/-- Check the operation and all its operands at the next effect. -/
def effect (p : Prog) (S : Sym) (o : Op) (args : List Nat) : Except String Sym := do
  let S ← advance p false p.fuel S
  let (ns, S) ← operation p S o
  unless ns == args do throw s!"the operands of {repr o} at {S.pc - 1} differ"
  return S

/-- Explicit limits are literals. An unrestricted call must read GAS. -/
def gasOperand (t : Table) : CallGas → Table × Nat
  | .all => t.op .gas []
  | .request n _ => t.lit (BitVec.ofNat 256 n)

def callEffect (p : Prog) (S : Sym) (o : Op) (gas : CallGas) (args : List Nat) : Except String Sym :=
  let (S, g) := S.node (gasOperand · gas)
  effect p S o (g :: args)

/-- As `effect`, the operation leaving a word only the run knows. -/
def effectResult (p : Prog) (S : Sym) (o : Op) (args : List Nat) : Except String (Sym × Nat) := do
  let S ← effect p S o args
  let (S, n) := S.atom
  return (S.push (.word n), n)

/-- Whether atoms from `pc` on are those the tests describe. -/
def shaped (p : Prog) (pc : Nat) : List (Atom → Bool) → Bool
  | [] => true
  | f :: fs => (p.atoms[pc]?.map f).getD false && shaped p (pc + 1) fs

def isPush (v : U256) : Atom → Bool
  | .op (.push _ w) => w == v
  | _ => false

def isOp (o : Op) : Atom → Bool
  | .op o' => o' == o
  | _ => false

/-- `Panic(code)`: the selector and the code stored at 0 and reverted with. -/
def panicAtoms (code : Nat) : List (Atom → Bool) :=
  [isPush 0x4e487b71, isPush 0, isOp .mstore, isPush (BitVec.ofNat 256 code), isPush 0x20,
    isOp .mstore, isPush 0x24, isPush 0x1c, isOp .revert]

/-- A revert with what the last call returned. -/
def bubbleAtoms : List (Atom → Bool) :=
  [isOp .returndatasize, isPush 0, isPush 0, isOp .returndatacopy, isOp .returndatasize,
    isPush 0, isOp .revert]

/-- A return of the `size` bytes after the end of the code. -/
def deployAtoms (size : Nat) : List (Atom → Bool) :=
  [isPush (BitVec.ofNat 256 size), (· == .pushEnd 0), isPush 0, isOp .codecopy,
    isPush (BitVec.ofNat 256 size), isPush 0, isOp .return]

/-- Runs atoms up to the ending that `pattern` describes, following jumps. -/
def terminal (p : Prog) (pattern : List (Atom → Bool)) : Nat → Sym → Except String Sym
  | 0, S => throw s!"no ending found from {S.pc}"
  | fuel + 1, S =>
    if shaped p S.pc pattern then pure S
    else
      match p.atoms[S.pc]? with
      | some (.label _) => terminal p pattern fuel { S with pc := S.pc + 1 }
      | _ =>
        match follow p S with
        | some S => terminal p pattern fuel S
        | none =>
          match internal p S with
          | .next S => terminal p pattern fuel S
          | .wrong why => throw why
          | .stop => throw s!"an ending of the wrong kind at {S.pc}: {repr p.atoms[S.pc]?}"

/-! ## Join points, loops and procedures -/

/-- A join point or the head of a loop in scope: a number for the jumps
recorded to it, how many words lie under its parameters (which the end of
a loop's turn checks), how many they are, and the size of the table where
it was declared. -/
structure Landing where
  id : Nat
  height : Nat
  params : Nat
  size : Nat

/-- The innermost loop: its landing, its head and the node of its index. -/
structure Loop where
  landing : Landing
  head : Label
  index : Nat

/-- What an invocation needs of a procedure checked. -/
structure Summary where
  entry : Label
  params : Nat
  results : Nat
  fresh : Bool
  floor : Nat

/-- What is in scope. -/
structure Ctx where
  joins : List (Ir.Join × Landing) := []
  loop : Option Loop := none
  /-- The procedures in scope; `none` for one not emitted. -/
  procs : List (Ir.Proc × Option Summary) := []
  /-- In a procedure's body, how many results a yield leaves. -/
  results : Option Nat := none
  /-- How many landings were declared around, to number the next. -/
  landings : Nat := 0

/-- A jump to a landing, as the walk found it: the label, the stack under
the label, the cells and the heap. -/
structure Record where
  id : Nat
  label : Label
  stack : List Entry
  cells : List (Nat × Nat)
  heap : Nat

/-- The entries from position `i` on that every record has where it was
declared, the others new atoms. -/
def agreed (size : Nat) (recs : List Record) : Table → List Entry → Nat → Table × List Entry
  | t, [], _ => (t, [])
  | t, e :: es, i =>
    let old := match e with
      | .word n => decide (n < size)
      | _ => true
    let (t, e) :=
      if old && recs.all (·.stack[i]? == some e) then (t, e)
      else
        let (t, a) := t.atom
        (t, .word a)
    let (t, rest) := agreed size recs t es (i + 1)
    (t, e :: rest)

/-- The state at a join point's label at `pc`, from the declaration's `D`
and the jumps to it. -/
def meet (D : Sym) (recs : List Record) (params : List Ir.Var) (pc : Nat) :
    Except String Sym := do
  let some r := recs.head? | throw "a join point without jumps"
  unless recs.all (·.stack.length == r.stack.length) do
    throw "jumps to a join point with stacks of different heights"
  let size := D.table.size
  let k := params.length
  -- The arguments are words, and where jumps differ, they leave words.
  unless recs.all fun r' => k ≤ r'.stack.length && (r'.stack.take k).all (·.isWord) &&
      (r'.stack.zip r.stack).all fun (x, y) => x == y || x.isWord && y.isWord do
    throw "jumps to a join point with labels where it takes words"
  let (t, base) := agreed size recs D.table (r.stack.drop k) k
  let cells := r.cells.filter fun (o, n) => n < size && recs.all (·.cells.lookup o == some n)
  let (t, heap) :=
    if r.heap < size && recs.all (·.heap == r.heap) then (t, r.heap) else t.atom
  let (t, as) := t.atoms k
  let S : Sym :=
    { D with table := t, stack := as.reverse.map .word ++ base, cells, counter := heap, heap, pc }
  return S.bindAll params as

/-- The state at a loop's head: new atoms for the index, the state and the
heap, the stack under them as at the entry, the cells `M`. -/
def head (S : Sym) (k : Nat) (base : List Entry) (M : List (Nat × Nat)) (pc : Nat) :
    Sym × Nat × List Nat :=
  let (S, index) := S.atom
  let (S, state) := S.atoms k
  let (S, heap) := S.atom
  ({ S with
      stack := state.reverse.map .word ++ .word index :: base, cells := M, counter := heap
      heap, pc },
    index, state)

/-- Whether the ends of a loop's turns agree with its head: the label, the
words under the index and the state, and the cells `M`. -/
def fits (id : Nat) (label : Label) (base : List Entry) (M : List (Nat × Nat))
    (recs : List Record) : Bool :=
  (recs.filter (·.id == id)).all fun r =>
    r.label == label && r.stack.drop (r.stack.length - base.length) == base &&
      M.all fun (o, n) => r.cells.lookup o == some n

/-- The cells of `M` that every end of a turn keeps. -/
def narrow (id : Nat) (M : List (Nat × Nat)) (recs : List Record) : List (Nat × Nat) :=
  M.filter fun (o, n) => (recs.filter (·.id == id)).all (·.cells.lookup o == some n)

/-- The test at a loop's head, from `H`: the index below the count, else a
jump to after the loop.  The state after it and where after the loop
starts. -/
def test (p : Prog) (H : Sym) (index count : Nat) : Except String (Sym × Nat) := do
  let H ← advance p false p.fuel H
  let (H, lt) := H.op .lt [index, count]
  unless p.atoms[H.pc]? == some (.op .jumpi) do throw s!"a loop's test expected at {H.pc}"
  let .label done :: .word c :: rest := H.stack | throw s!"a loop's test at {H.pc} is malformed"
  unless H.table.truth H.table.size c == (true, lt) do
    throw s!"a loop's test at {H.pc} tests another word"
  let some after := p.target done | throw s!"a loop ends at the undefined label {done}"
  return ({ H with stack := rest, pc := H.pc + 1 }, after)

/-! ## The walk -/

/-- Checks the assembly from `S` against intermediate code: the jumps it
makes to landings around, or why it is not that code. -/
def walk (p : Prog) (ctx : Ctx) : Ir.Code → Sym → Except String (List Record)
  | .let_ v e rest, S => do
    let (S, n) ← num p.cert.runtimeSize S e
    walk p ctx rest (S.bind v n)
  | .sload v region key rest, S => do
    let (S, k) ← num p.cert.runtimeSize S key
    let (S, n) ← effectResult p S (if region == .persistent then .sload else .tload) [k]
    walk p ctx rest (S.bind v n)
  | .sstore region key value rest, S => do
    let (S, ns) ← nums p.cert.runtimeSize S [key, value]
    let S ← effect p S (if region == .persistent then .sstore else .tstore) ns
    walk p ctx rest S
  | .mload v offset rest, S => do
    let (S, o) ← num p.cert.runtimeSize S offset
    let (S, n) ← effectResult p S .mload [o]
    walk p ctx rest (S.bind v n)
  | .mstore offset value rest, S => do
    let (S, ns) ← nums p.cert.runtimeSize S [offset, value]
    walk p ctx rest (← effect p S .mstore ns)
  | .mstore8 offset value rest, S => do
    let (S, ns) ← nums p.cert.runtimeSize S [offset, value]
    walk p ctx rest (← effect p S .mstore8 ns)
  | .mcopy target source size rest, S => do
    let (S, ns) ← nums p.cert.runtimeSize S [target, source, size]
    walk p ctx rest (← effect p S .mcopy ns)
  | .calldatacopy target source size rest, S => do
    let (S, ns) ← nums p.cert.runtimeSize S [target, source, size]
    walk p ctx rest (← effect p S .calldatacopy ns)
  | .codecopy target source size rest, S => do
    let (S, ns) ← nums p.cert.runtimeSize S [target, source, size]
    walk p ctx rest (← effect p S .codecopy ns)
  | .returndatacopy target source size rest, S => do
    let (S, ns) ← nums p.cert.runtimeSize S [target, source, size]
    walk p ctx rest (← effect p S .returndatacopy ns)
  | .returndatasize v rest, S => do
    let (S, n) ← effectResult p S .returndatasize []
    walk p ctx rest (S.bind v n)
  | .alloc v size rest, S => do
    -- The variable is `heapBase` past the heap; the heap grows by the size
    -- rounded up to words, `(size + 31) & ~31` on words.
    let (S, n) ← num p.cert.runtimeSize S size
    let (S, base) := S.lit (BitVec.ofNat 256 p.cert.heapBase)
    let (S, address) := S.op .add [S.heap, base]
    let (S, w) := S.lit 31
    let (S, sum) := S.op .add [w, n]
    let (S, mask) := S.op .not [w]
    let (S, rounded) := S.op .and [mask, sum]
    let (S, heap) := S.op .add [S.heap, rounded]
    walk p ctx rest { S.bind v address with heap }
  | .keccak v offset size rest, S => do
    let (S, ns) ← nums p.cert.runtimeSize S [offset, size]
    let (S, n) ← effectResult p S .keccak256 ns
    walk p ctx rest (S.bind v n)
  | .log topics offset size rest, S => do
    if h : topics.length < 5 then
      let (S, ns) ← nums p.cert.runtimeSize S (offset :: size :: topics)
      walk p ctx rest (← effect p S (.log ⟨topics.length, h⟩) ns)
    else throw "a log with more than four topics"
  | .call ok spec target value offset size out outSize rest, S => do
    let (S, ns) ← nums p.cert.runtimeSize S
      (if spec.kind.noTransfer then [target, offset, size, out, outSize]
        else [target, value, offset, size, out, outSize])
    let S ← callEffect p S (callOp spec.kind) spec.gas ns
    let (S, n) := S.atom
    walk p ctx rest ((S.push (.word n)).bind ok n)
  | .create v value offset size salt rest, S => do
    let (S, ns) ← nums p.cert.runtimeSize S (value :: offset :: size :: salt.toList)
    let (S, n) ← effectResult p S (createOp salt) ns
    walk p ctx rest (S.bind v n)
  | .extcodesize v account rest, S => do
    let (S, a) ← num p.cert.runtimeSize S account
    let (S, n) ← effectResult p S .extcodesize [a]
    walk p ctx rest (S.bind v n)
  | .balance v account rest, S => do
    let (S, a) ← num p.cert.runtimeSize S account
    let (S, self) := S.op .address []
    let S ← advance p false p.fuel S
    let (S, n) ←
      if a == self && p.atoms[S.pc]? == some (.op .selfbalance) then
        effectResult p S .selfbalance []
      else effectResult p S .balance [a]
    walk p ctx rest (S.bind v n)
  | .branch condition nonzero zero, S => do
    let (S, c) ← num p.cert.runtimeSize S condition
    let S ← advance p false p.fuel S
    unless p.atoms[S.pc]? == some (.op .jumpi) do throw s!"a branch expected at {S.pc}"
    let .label l :: .word n :: rest := S.stack | throw s!"a branch at {S.pc} is malformed"
    let some taken := p.target l | throw s!"a branch to the undefined label {l}"
    let (negated, core) := S.table.truth S.table.size n
    let (negated', core') := S.table.truth S.table.size c
    unless core == core' do throw s!"the branch at {S.pc} tests another word"
    let S := { S with stack := rest }
    -- The jump is taken when the condition is not zero, or, negated, when it is.
    let (whenNonzero, whenZero) :=
      if negated == negated' then (taken, S.pc + 1) else (S.pc + 1, taken)
    let a ← walk p ctx nonzero { S with pc := whenNonzero }
    let b ← walk p ctx zero { S with pc := whenZero }
    return a ++ b
  | .join j params body scope, S => do
    let id := ctx.landings
    let landing := { id, height := S.stack.length, params := params.length, size := S.table.size }
    let o ← walk p { ctx with joins := (j, landing) :: ctx.joins, landings := id + 1 } scope S
    let (mine, others) := o.partition (·.id == id)
    match mine with
    | [] => return others
    | r :: _ =>
      unless mine.all (·.label == r.label) do throw s!"jumps to the join point {j} differ"
      let some landed := p.target r.label | throw s!"a jump to the undefined label {r.label}"
      let B ← meet S mine params landed
      let b ← walk p { ctx with landings := id + 1 } body B
      return others ++ b
  | .jump j args, S => do
    let some l := ctx.joins.lookup j | throw s!"a jump to the unknown join point {j}"
    let (S, ns) ← nums p.cert.runtimeSize S args
    let S ← advance p false p.fuel S
    unless p.atoms[S.pc]? == some (.op .jump) do throw s!"a jump expected at {S.pc}"
    let .label to :: rest := S.stack | throw s!"a jump at {S.pc} to no label"
    -- The words under the arguments may have been pushed after the join
    -- point was declared: `meet` checks that every jump leaves as many.
    unless ns.length == l.params && rest.take l.params == ns.reverse.map .word do
      throw s!"the jump at {S.pc} lands with other words"
    unless S.counter == S.heap do throw s!"the jump at {S.pc} leaves the counter behind"
    return [{ id := l.id, label := to, stack := rest, cells := S.cells, heap := S.heap }]
  | .loop count index state init body after, S => do
    let (S, cnt) ← num p.cert.runtimeSize S count
    let (S, first) := S.lit 0
    let (S, inits) ← nums p.cert.runtimeSize S init
    -- The head is not the label the code may start at, where a jump landed.
    let S := match p.atoms[S.pc]? with
      | some (.label _) => { S with pc := S.pc + 1 }
      | _ => S
    let S ← advance p true p.fuel S
    let some (.label label) := p.atoms[S.pc]? | throw s!"a loop's head expected at {S.pc}"
    let k := state.length
    -- As many initial words as the state has variables, then the index and the count.
    unless inits.length == k &&
        S.stack.take (k + 2) == inits.reverse.map .word ++ [.word first, .word cnt] do
      throw s!"the loop at {S.pc} starts with other words"
    unless S.counter == S.heap do throw s!"the loop at {S.pc} starts behind the counter"
    let base := S.stack.drop (k + 1)
    let id := ctx.landings
    let landing := { id, height := base.length, params := k + 1, size := S.table.size }
    let inner (idx : Nat) : Ctx :=
      { ctx with loop := some { landing, head := label, index := idx }, landings := id + 1 }
    -- A turn from the head with the cells `M`: the body's walk, and the
    -- state after the test.
    let turn (M : List (Nat × Nat)) : Except String (List Record × Sym × Nat × List Nat) := do
      let (H, idx, values) := head S k base M (S.pc + 1)
      let (H, after) ← test p H idx cnt
      let o ← walk p (inner idx) body ((H.bind index idx).bindAll state values)
      return (o, { H with pc := after }, idx, values)
    let (o, H, values) ← do
      let (o, H, _, values) ← turn S.cells
      if fits id label base S.cells o then pure (o, H, values)
      else
        let M := narrow id S.cells o
        let (o, H, _, values) ← turn M
        unless fits id label base M o do
          throw s!"the turns of the loop at {S.pc} end with other words"
        pure (o, H, values)
    let a ← walk p { ctx with landings := id + 1 } after
      ({ H with vars := S.vars }.bindAll state values)
    return o.filter (·.id != id) ++ a
  | .continue_ state, S => do
    let some l := ctx.loop | throw "the end of a turn outside a loop"
    let (S, ns) ← nums p.cert.runtimeSize S state
    let (S, one) := S.lit 1
    let (S, next) := S.op .add [l.index, one]
    let S ← advance p false p.fuel S
    unless p.atoms[S.pc]? == some (.op .jump) do throw s!"the end of a turn expected at {S.pc}"
    let .label to :: rest := S.stack | throw s!"the end of a turn at {S.pc} jumps to no label"
    unless to == l.head && ns.length + 1 == l.landing.params &&
        rest.length == l.landing.height + l.landing.params &&
        rest.take l.landing.params == ns.reverse.map .word ++ [.word next] do
      throw s!"the end of a turn at {S.pc} lands with other words"
    unless S.counter == S.heap do throw s!"the end of a turn at {S.pc} leaves the counter behind"
    return [{ id := l.landing.id, label := to, stack := rest, cells := S.cells, heap := S.heap }]
  | .proc q params body scope, S => do
    match p.cert.bodies.find? fun b => b.params == params && b.code == body with
    | none => walk p { ctx with procs := (q, none) :: ctx.procs } scope S
    | some b =>
      let some entry := p.target b.entry
        | throw s!"a procedure at the undefined label {b.entry}"
      let (t, empty) := ({} : Table).lit 0
      let (t, h) := if b.fresh then (t, empty) else t.atom
      let (t, as) := t.atoms params.length
      let B : Sym :=
        { table := t, stack := .back :: as.reverse.map .word, counter := h, heap := h
          pc := entry, floor := b.floor }
      let o ← walk p { procs := ctx.procs, results := some b.results } body (B.bindAll params as)
      unless o.isEmpty do throw s!"the procedure at {b.entry} jumps to a landing outside it"
      let summary :=
        { entry := b.entry, params := params.length, results := b.results, fresh := b.fresh
          floor := b.floor }
      walk p { ctx with procs := (q, some summary) :: ctx.procs } scope S
  | .invoke q args results rest, S => do
    let some (some f) := ctx.procs.lookup q | throw s!"an invocation of {q}, not emitted"
    unless args.length == f.params && results.length == f.results do
      throw s!"an invocation of {q} with the wrong number of arguments or results"
    let (S, ns) ← nums p.cert.runtimeSize S args
    let S ← advance p false p.fuel S
    unless p.atoms[S.pc]? == some (.op .jump) do throw s!"an invocation expected at {S.pc}"
    let .label entry :: .label back :: below := S.stack
      | throw s!"the invocation at {S.pc} does not push where to return"
    unless entry == f.entry && below.take f.params == ns.reverse.map .word &&
        f.params ≤ below.length do
      throw s!"the invocation at {S.pc} enters with other words"
    unless S.counter == S.heap && (!f.fresh || S.table.literal? S.heap == some 0) do
      throw s!"the invocation at {S.pc} enters with another heap"
    unless S.floor ≤ f.floor do throw s!"the invocation at {S.pc} may write the invoker's cells"
    let some resume := p.target back | throw s!"an invocation returns to the undefined {back}"
    let (S, rs) := S.atoms f.results
    let (S, h) := S.atom
    -- The body writes no cell before its floor: those stay known.
    let S :=
      { S with
        stack := rs.reverse.map Entry.word ++ below.drop f.params
        cells := S.cells.filter (·.1 < f.floor), counter := h, heap := h, pc := resume }
    walk p ctx rest (S.bindAll results rs)
  | .yield results, S => do
    let some k := ctx.results | throw "a yield outside a procedure"
    unless results.length == k do throw "a yield of the wrong number of results"
    let (S, ns) ← nums p.cert.runtimeSize S results
    let S ← advance p false p.fuel S
    unless p.atoms[S.pc]? == some (.op .jump) && S.stack == .back :: ns.reverse.map .word do
      throw s!"the return at {S.pc} leaves other words"
    unless S.counter == S.heap do throw s!"the return at {S.pc} leaves the counter behind"
    return []
  | .stop, S => do
    let S ← settle p p.fuel S
    unless p.atoms[S.pc]? == some (.op .stop) do throw s!"a stop expected at {S.pc}"
    return []
  | .ret offset size, S => do
    let (S, ns) ← nums p.cert.runtimeSize S [offset, size]
    let S ← settle p p.fuel S
    let (args, S) ← operation p S .return
    unless args == ns do throw s!"the return at {S.pc - 1} returns other bytes"
    return []
  | .revert offset size, S => do
    let (S, ns) ← nums p.cert.runtimeSize S [offset, size]
    let S ← settle p p.fuel S
    let (args, S) ← operation p S .revert
    unless args == ns do throw s!"the revert at {S.pc - 1} reverts with other bytes"
    return []
  | .limit .., S => do
    let _ ← terminal p (panicAtoms 0x41) (2 * p.fuel) S
    return []
  | .panic code, S => do
    let _ ← terminal p (panicAtoms code) (2 * p.fuel) S
    return []
  | .bubble, S => do
    let _ ← terminal p bubbleAtoms (2 * p.fuel) S
    return []
  | .deploy, S => do
    let _ ← terminal p (deployAtoms p.cert.runtimeSize) (2 * p.fuel) S
    return []

/-- Why assembly is not the code intermediate code emitted, if it is not. -/
def verdict (program : Ir.Code) (code : Array Instr) (cert : Certificate) : Except String Unit := do
  let p := Prog.of code cert
  unless p.distinct do throw "a label is defined twice"
  unless cert.runtimeSize < 2 ^ 256 do throw "the runtime code is too long"
  unless cert.frame + 32 ≤ cert.heapBase do throw "the heap starts within the counter"
  unless cert.heapBase < 2 ^ 64 do throw "the heap starts past 2 ^ 64"
  let (t, empty) := ({} : Table).lit 0
  let o ← walk p {} program { table := t, stack := [], counter := empty, heap := empty, pc := 0 }
  unless o.isEmpty do throw "a jump to a landing outside the code"

/-- Whether assembly is the code intermediate code emitted. -/
def check (program : Ir.Code) (code : Array Instr) (cert : Certificate) : Bool :=
  (verdict program code cert).isOk

/-- The certificate of the last pass of emission. -/
def certificate (g : Emitter) (frame runtimeSize : Nat) : Certificate :=
  { frame, heapBase := frame + 32 * (g.cells + 1), runtimeSize
    bodies := g.bodies.toList.filterMap fun b =>
      if g.done.contains b.entry then
        some
          { entry := b.entry, params := b.params, code := b.code
            results := (g.arities.lookup b.entry).getD 0
            fresh := (g.entered.lookup b.entry).getD false
            floor := frame + 32 * ((g.bases.lookup b.entry).getD 0 + 1) }
      else none }

end Check

/-- `emitted`'s code, checked, with the certificate it was checked with. -/
def emittedChecked (program : Ir.Code) (scratch : Nat) (runtimeSize : Nat := 0) :
    Except String (Array Evm.Instr × Check.Certificate) := do
  let g ← emission program scratch runtimeSize
  let cert := Check.certificate g (32 * ((scratch + 31) / 32)) runtimeSize
  match Check.verdict program g.code cert with
  | .ok () => return (g.code, cert)
  | .error why => throw s!"the emitted code does not check: {why}"

end Omegyu.Compile.Emit
