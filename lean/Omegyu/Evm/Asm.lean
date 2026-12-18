import Std.Data.HashMap
import Omegyu.Evm.Opcode

/-!
# Assembly

Instructions with symbolic jump targets and a symbolic end, and their
layout as code.

A push of a label's position, or of the end of the code plus some bytes,
takes as few bytes as its number needs: `PUSH0` for zero, `PUSH1` below
256, `PUSH2` below 65536.  The widths and the positions depend on each
other, and are found from the widest, as the reference compiler's encoder
finds them: every push first takes the fewest bytes that hold every number
pushed when all take one width, then each the bytes of its number under
the widths before, until no width changes.  A narrower push only moves the
code after it down and the end with it, so the widths only shrink and the
rounds end, with every number held.
-/

namespace Omegyu.Evm

/-- A jump target. -/
abbrev Label := Nat

/-- An instruction of assembly. -/
inductive Instr where
  | op (op : Op)
  /-- A `JUMPDEST` that jumps can name. -/
  | label (label : Label)
  /-- Pushes the position of a label. -/
  | pushLabel (label : Label)
  /-- Pushes the size of the whole code plus `extra`: where data appended to
  the code starts. -/
  | pushEnd (extra : Nat)
  /-- Calls the procedure at `entry`: pushes `back`, where it returns, and
  jumps.  The procedure takes the `takes` words under that address and
  leaves `leaves` in their place; it uses the address only to `leave`. -/
  | call (entry back : Label) (takes leaves : Nat)
  /-- Returns from a procedure: jumps to the address on top of the stack,
  which a `call` pushed. -/
  | leave
  deriving Repr, DecidableEq, Inhabited

instance : Coe Op Instr := ⟨.op⟩

/-- What a push of a position pushes: a label's position, or the size of
the code plus some bytes. -/
inductive Pushed where
  | label (l : Label)
  | end_ (extra : Nat)

namespace Instr

/-- The positions an instruction pushes, in order. -/
def pushes : Instr → List Pushed
  | pushLabel l => [.label l]
  | pushEnd extra => [.end_ extra]
  | call entry back _ _ => [.label back, .label entry]
  | _ => []

/-- The bytes an instruction takes when each push of a position holds the
bytes `width` gives after the opcode. -/
def size (width : Pushed → Nat) : Instr → Nat
  | op o => o.size
  | label _ | leave => 1
  | i@(call ..) => i.pushes.foldl (fun n p => n + 1 + width p) 1
  | i => i.pushes.foldl (fun n p => n + 1 + width p) 0

end Instr

/-- The bytes a push of a number holds after its opcode. -/
def positionBytes (position : Nat) : Nat := (Op.byteLength (BitVec.ofNat 256 position)).val

/-- Code laid out: the position of each label and the end. -/
structure Placed where
  position : Std.HashMap Label Nat
  size : Nat

/-- The number a push of a position pushes in code laid out, if its label
is defined. -/
def Placed.value (placed : Placed) : Pushed → Option Nat
  | .label l => placed.position[l]?
  | .end_ extra => some (placed.size + extra)

/-- Code laid out when each push of a position holds the bytes `width`
gives, or the label defined twice. -/
def positions (code : Array Instr) (width : Pushed → Nat) : Except String Placed := do
  let mut table : Std.HashMap Label Nat := {}
  let mut position := 0
  for instr in code do
    if let .label l := instr then
      if table.contains l then throw s!"label {l} is defined twice"
      table := table.insert l position
    position := position + instr.size width
  return { position := table, size := position }

/-- Lays code out with each label's position and the end pushed in the
fewest bytes. -/
def place (code : Array Instr) : Except String Placed := do
  let extra := code.foldl (init := 0) fun m i =>
    match i with
    | .pushEnd e => max m e
    | _ => m
  -- The fewest bytes that hold every number pushed when all pushes take them.
  let mut uniform := 32
  for w in [1:32] do
    let placed ← positions code fun _ => w
    if placed.size + extra < 256 ^ w then
      uniform := w
      break
  let mut placed ← positions code fun _ => uniform
  -- Each round narrows a push or ends, so a round per byte of every push
  -- suffices.
  for _ in [0:2 * uniform * code.size + 1] do
    let width (p : Pushed) : Nat := ((placed.value p).map positionBytes).getD uniform
    let next ← positions code width
    if next.size == placed.size then break
    placed := next
  return placed

/-- The bytes of assembled code. -/
def codeSize (code : Array Instr) : Except String Nat := (·.size) <$> place code

/-- The code of an assembly program. -/
def assemble (code : Array Instr) : Except String ByteArray := do
  let placed ← place code
  let mut out := ByteArray.empty
  for instr in code do
    match instr with
    | .op o => out := out ++ o.encode
    | .label _ => out := out ++ Op.jumpdest.encode
    | .leave => out := out ++ Op.jump.encode
    | i =>
      for p in i.pushes do
        match placed.value p with
        | none => throw s!"a label pushed is not defined"
        | some n => out := out ++ (Op.pushWord (BitVec.ofNat 256 n)).encode
      if let .call .. := i then out := out ++ Op.jump.encode
  if out.size ≠ placed.size then
    throw s!"the code is {out.size} bytes, laid out as {placed.size}"
  return out

end Omegyu.Evm
