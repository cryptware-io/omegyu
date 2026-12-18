import Std.Data.HashMap
import Omegyu.Evm.Machine

/-!
# Values the checker of emitted code knows

`Omegyu/Compile/Emit/Check.lean` runs emitted assembly symbolically beside
the intermediate code it came from.  The words it knows are nodes of a
table, each numbered once: a literal, the end of the code plus some bytes,
a pure operation of the machine on earlier nodes, or an atom, a word only
the run knows, such as what an effect returned or a parameter of a join
point.  An operation is added in a normal form and found again when an
equal one is in the table, so a word computed twice in ways the emitter
may choose between is one node: operands of a commutative operation are
ordered, `GT` and `SGT` become `LT` and `SLT` of exchanged operands, adding
zero adds nothing, the end of the code plus a literal is one node, and an
operation of arithmetic on literals is the literal the machine computes.

A node's word is what the machine computes from its operands' words, in
the call and block the code runs in.  Atoms are never shared: two atoms
are two words.  The index that finds a node again is checked on each use,
so nothing rests on the hash map being right.
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu.Evm

/-- A word the checker knows of. -/
inductive Node where
  | lit (w : U256)
  /-- A word only the run knows. -/
  | atom
  /-- The end of the code plus `extra` bytes, as `Instr.pushEnd` pushes. -/
  | codeEnd (extra : Nat)
  /-- A pure operation on the words of earlier nodes, the top operand first. -/
  | op (o : Op) (args : List Nat)
  deriving DecidableEq, Repr, Inhabited

def Node.hash : Node → UInt64
  | lit w => mixHash 1 (Hashable.hash w.toNat)
  | atom => 2
  | codeEnd e => mixHash 3 (Hashable.hash e)
  | op o args => mixHash (Hashable.hash o.opcode.toNat) (Hashable.hash args)

instance : Hashable Node := ⟨Node.hash⟩

/-- The operations whose word depends on their operands alone. -/
def arithmetic : Op → Bool
  | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .addmod | .mulmod | .exp
  | .signextend | .lt | .gt | .slt | .sgt | .eq | .iszero | .and | .or | .xor | .not
  | .byte | .shl | .shr | .sar => true
  | _ => false

/-- The operations a node may be: arithmetic, and the facts of the call and
the block that emitted code reads.  `GAS` is a constant of the machine. -/
def pureOp (o : Op) : Bool :=
  arithmetic o ||
    match o with
    | .address | .caller | .origin | .callvalue | .calldatasize | .calldataload | .codesize
    | .timestamp | .number | .chainid | .coinbase | .prevrandao | .gaslimit
    | .basefee | .blobbasefee | .gasprice | .blockhash | .blobhash | .gas => true
    | _ => false

/-- A scene that arithmetic does not read. -/
def quiet : Scene := { world := {} }

/-- A message that arithmetic does not read. -/
def nobody : Message := { self := 0, code := .empty, caller := 0, origin := 0 }

/-- The word a pure operation leaves on words, as the machine computes it in
a call of `msg` in `block`. -/
def compute (msg : Message) (block : Block) (o : Op) (ws : List U256) : Option U256 :=
  if pureOp o then
    match o.plan msg block quiet ws with
    | .reach [] effect =>
      match effect () with
      | .next [v] _ => some v
      | _ => none
    | _ => none
  else none

/-- The operations whose two operands commute. -/
def commutes : Op → Bool
  | .add | .mul | .and | .or | .xor | .eq => true
  | _ => false

/-- The nodes, and an index that finds each node but atoms. -/
structure Table where
  nodes : Array Node := #[]
  index : Std.HashMap Node Nat := {}

namespace Table

def size (t : Table) : Nat := t.nodes.size

/-- The table with a node added at the end, and its number. -/
def push (t : Table) (n : Node) : Table × Nat :=
  let i := t.nodes.size
  ({ nodes := t.nodes.push n, index := if n == .atom then t.index else t.index.insert n i }, i)

/-- The number of a node: an equal one's, else a new one's.  An atom is
always new. -/
def add (t : Table) (n : Node) : Table × Nat :=
  if n == .atom then t.push n
  else
    match t.index[n]? with
    | some i => if t.nodes[i]? == some n then (t, i) else t.push n
    | none => t.push n

/-- A new atom. -/
def atom (t : Table) : Table × Nat := t.push .atom

/-- New atoms, as many as asked. -/
def atoms (t : Table) : Nat → Table × List Nat
  | 0 => (t, [])
  | n + 1 =>
    let (t, a) := t.atom
    let (t, as) := t.atoms n
    (t, a :: as)

def lit (t : Table) (w : U256) : Table × Nat := t.add (.lit w)

/-- The literal a node is, if it is one. -/
def literal? (t : Table) (i : Nat) : Option U256 :=
  match t.nodes[i]? with
  | some (.lit w) => some w
  | _ => none

/-- The literals nodes are, if all are. -/
def literals? (t : Table) : List Nat → Option (List U256)
  | [] => some []
  | i :: is => do return (← t.literal? i) :: (← t.literals? is)

/-- The number of a pure operation on nodes, in normal form. -/
def op (t : Table) (o : Op) (args : List Nat) : Table × Nat :=
  match (t.literals? args).bind fun ws => if arithmetic o then compute nobody {} o ws else none with
  | some w => t.lit w
  | none =>
    match o, args with
    | .gt, [a, b] => t.add (.op .lt [b, a])
    | .sgt, [a, b] => t.add (.op .slt [b, a])
    | .add, [a, b] =>
      if t.literal? a == some 0 then (t, b)
      else if t.literal? b == some 0 then (t, a)
      else
        match t.nodes[a]?, t.nodes[b]? with
        | some (.codeEnd e), some (.lit k) | some (.lit k), some (.codeEnd e) =>
          t.add (.codeEnd (e + k.toNat))
        | _, _ => t.add (.op .add [min a b, max a b])
    | o, [a, b] => if commutes o then t.add (.op o [min a b, max a b]) else t.add (.op o [a, b])
    | o, args => t.add (.op o args)

/-- What a branch on a node tests: `(negated, core)`, the node being
nonzero exactly when `core` is, or, if `negated`, exactly when `core` is
zero.  `ISZERO` negates; `fuel` bounds the operations looked through. -/
def truth (t : Table) : Nat → Nat → Bool × Nat
  | 0, n => (false, n)
  | fuel + 1, n =>
    match t.nodes[n]? with
    | some (.op .iszero [a]) =>
      let (negated, core) := t.truth fuel a
      (!negated, core)
    | _ => (false, n)

end Table
end Omegyu.Compile.Emit.Check
