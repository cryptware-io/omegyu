import Omegyu.Evm.Asm.Semantics

/-!
# Checking assembled code

`assemble` lays code out by a fixpoint on the widths of its pushes, which
no proof covers.  `decodesBack` checks what it returns: the bytes, read from
their start with `Op.decode`, are the atoms of the assembly in order, each
within the bytes and the last ending where they do, each label a `JUMPDEST`
at the position its pushes push, and each push of the end the size of the
bytes plus its extra.  `Omegyu/Evm/Law/Assemble.lean` proves that bytes it
accepts run as their assembly means (`assemble_sound`).
-/

namespace Omegyu.Evm

/-- Whether an atom is the instruction `op` read at position `p` of code of
`size` bytes, `cert` giving the position of each label. -/
def Atom.decodesAs (size : Nat) (cert : Label → Option Nat) (p : Nat) (op : Op) : Atom → Bool
  | .op o => op == o
  | .label l => op == .jumpdest && cert l == some p
  | .pushLabel l =>
    match op, cert l with
    | .push _ v, some q => v.toNat == q
    | _, _ => false
  | .pushEnd extra =>
    match op with
    | .push _ v => v == BitVec.ofNat 256 (size + extra)
    | _ => false

namespace Asm

/-- Whether bytes read from position `p` on are atoms, each instruction
within the bytes, the last ending where they do. The target checks
these same positions, skipping push immediates. -/
def decodesFrom (bytes : ByteArray) (cert : Label → Option Nat) (permits : Nat → Bool) :
    List Atom → Nat → Bool
  | [], p => p == bytes.size
  | a :: rest, p =>
    let op := Op.decode bytes p
    permits p && decide (p + op.size ≤ bytes.size) && a.decodesAs bytes.size cert p op &&
      decodesFrom bytes cert permits rest (p + op.size)

/-- The position of each label's first definition in bytes read as atoms
from `p` on. -/
def labelPositions (bytes : ByteArray) :
    List Atom → Nat → Std.HashMap Label Nat → Std.HashMap Label Nat
  | [], _, table => table
  | a :: rest, p, table =>
    let table :=
      match a with
      | .label l => if table.contains l then table else table.insert l p
      | _ => table
    labelPositions bytes rest (p + (Op.decode bytes p).size) table

end Asm

/-- Whether bytes, read from their start, are the assembly laid out: its
atoms in order to the end of the bytes, each label at the position its
pushes push. -/
def decodesBack (code : Array Instr) (bytes : ByteArray)
    (permits : ByteArray → Nat → Bool := fun _ _ => true) : Bool :=
  let atoms := code.toList.flatMap Instr.atoms
  let table := Asm.labelPositions bytes atoms 0 {}
  decide (bytes.size < 2 ^ 256) && Asm.decodesFrom bytes (table[·]?) (permits bytes) atoms 0

/-- The code of an assembly program, checked to decode back to it. -/
def assembleChecked (code : Array Instr)
    (permits : ByteArray → Nat → Bool := fun _ _ => true) : Except String ByteArray := do
  let bytes ← assemble code
  unless decodesBack code bytes permits do
    throw "the assembled code does not decode to the required instructions on this target"
  return bytes

end Omegyu.Evm
