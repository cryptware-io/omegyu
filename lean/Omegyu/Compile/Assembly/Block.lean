import Std.Data.HashSet
import Omegyu.Evm.Asm
import Omegyu.Compile.Assembly.Cost

/-!
# Blocks of assembly

Assembly cut into blocks: straight code that starts at a label, or at the
start, and ends in a jump, a conditional jump, a halt, or a fall into the
next label.  The passes of the optimiser read and write blocks; code is cut
into them once and written back once, with a `JUMPDEST` only where a jump
goes.

Code is cut only when every label it pushes is pushed for the jump that
follows, and when it does not read its own position (`PC`): then every
path is known and the blocks can move.  A call pushes the label it
returns to as well, and a return jumps to it: that label is a target of
the call, and the procedure only moves the address and leaves with it.
-/

namespace Omegyu.Compile.Assembly

open Omegyu.Evm (Op Instr Label)

/-- The instruction of an item. -/
def Item.instr : Item → Instr
  | .op o => .op o
  | .pushEnd extra => .pushEnd extra

/-- How a block ends. -/
inductive Exit where
  /-- A jump. -/
  | jump (target : Label)
  /-- Into the next block, which has this label. -/
  | fall (next : Label)
  /-- A conditional jump to `taken`, falling into `next` when the word on
  top is zero. -/
  | branch (taken next : Label)
  /-- A halting instruction. -/
  | halt (op : Op)
  /-- A call of the procedure at `entry`, which returns to `back`, taking
  `takes` words and leaving `leaves`. -/
  | call (entry back : Label) (takes leaves : Nat)
  /-- A return from a procedure, to an address a call pushed. -/
  | leave
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Exit

/-- The labels an exit goes to, a call's return included. -/
def targets : Exit → List Label
  | jump l | fall l => [l]
  | branch t f => [t, f]
  | call e b _ _ => [e, b]
  | halt _ | leave => []

/-- The labels an exit pushes. -/
def pushed : Exit → List Label
  | jump l | branch l _ => [l]
  | call e b _ _ => [b, e]
  | _ => []

/-- The exit with its labels renamed. -/
def relabel (f : Label → Label) : Exit → Exit
  | jump l => jump (f l)
  | fall l => fall (f l)
  | branch t n => branch (f t) (f n)
  | halt o => halt o
  | call e b t g => call (f e) (f b) t g
  | leave => leave

end Exit

/-- Straight code from a label to an exit. -/
structure Block where
  label : Label
  body : Array Item
  exit : Exit
  deriving DecidableEq, Repr, Inhabited

/-- The state of cutting code into blocks. -/
structure Cutting where
  blocks : Array Block := #[]
  /-- The open block's label and body. -/
  label : Label
  body : Array Item := #[]
  /-- Whether the open block is empty and no code falls into it, so that a
  label that follows names it. -/
  unnamed : Bool := true
  /-- A label no code has. -/
  fresh : Label

namespace Cutting

/-- Closes the open block with an exit, and opens one with a label. -/
def close (c : Cutting) (exit : Exit) (next : Label) (unnamed : Bool) : Cutting :=
  { c with blocks := c.blocks.push ⟨c.label, c.body, exit⟩, label := next, body := #[], unnamed }

/-- Closes the open block with an exit that does not fall, and opens one
that a label may name. -/
def stop (c : Cutting) (exit : Exit) : Cutting :=
  { c.close exit c.fresh true with fresh := c.fresh + 1 }

/-- The blocks once the code ends: running past its end halts as `STOP`. -/
def finish (c : Cutting) : Array Block :=
  if c.unnamed then c.blocks else c.blocks.push ⟨c.label, c.body, .halt .stop⟩

end Cutting

/-- Cuts instructions into blocks after those already cut. -/
def cutFrom : List Instr → Cutting → Option (Array Block)
  | [], c => some c.finish
  | .label l :: rest, c =>
    if c.unnamed then cutFrom rest { c with label := l, unnamed := false }
    else cutFrom rest (c.close (.fall l) l false)
  | .pushLabel l :: .op .jump :: rest, c => cutFrom rest (c.stop (.jump l))
  | .pushLabel l :: .op .jumpi :: .label m :: rest, c =>
    cutFrom rest (c.close (.branch l m) m false)
  | .pushLabel l :: .op .jumpi :: rest, c =>
    cutFrom rest { c.close (.branch l c.fresh) c.fresh false with fresh := c.fresh + 1 }
  | .pushLabel _ :: _, _ => none
  | .call e b t g :: rest, c => cutFrom rest (c.stop (.call e b t g))
  | .leave :: rest, c => cutFrom rest (c.stop .leave)
  | .pushEnd extra :: rest, c =>
    cutFrom rest { c with body := c.body.push (.pushEnd extra), unnamed := false }
  | .op o :: rest, c =>
    if o == .jump || o == .jumpi || o == .pc then none
    else if halting o then cutFrom rest (c.stop (.halt o))
    else cutFrom rest { c with body := c.body.push (.op o), unnamed := false }

/-- The blocks of code, the entry's first, or `none` when the code is not
of the shape the passes read: it computes a jump's target, pushes a label
for anything but a jump, reads its own position, or names a label it does
not define once. -/
def cut (code : Array Instr) : Option (Array Block) := do
  let fresh := code.foldl (init := 0) fun m i =>
    match i with
    | .label l | .pushLabel l => max m (l + 1)
    | .call e b _ _ => max m (max e b + 1)
    | _ => m
  let blocks ← cutFrom code.toList { label := fresh, fresh := fresh + 1 }
  let defined := blocks.foldl (fun s b => s.insert b.label) ({} : Std.HashSet Label)
  guard (defined.size == blocks.size)
  guard (blocks.all fun b => b.exit.targets.all defined.contains)
  guard (!blocks.isEmpty)
  return blocks

/-- The blocks with their labels numbered in their order from zero. -/
def renumber (blocks : Array Block) : Array Block :=
  let number : Std.HashMap Label Label :=
    blocks.foldl (fun (m : Std.HashMap Label Label) b => m.insert b.label m.size) {}
  let name (l : Label) : Label := number.getD l (blocks.size + l)
  blocks.map fun b => { b with label := name b.label, exit := b.exit.relabel name }

/-- The instructions of blocks in their order: a label where a jump goes,
the body and the exit, a fall into the next block being nothing. -/
def toCode (blocks : Array Block) : Array Instr := Id.run do
  let mut ends : Array (Array Instr) := #[]
  for h : i in [0:blocks.size] do
    let next := blocks[i + 1]?.map (·.label)
    let goto (l : Label) : Array Instr :=
      if next == some l then #[] else #[.pushLabel l, .op .jump]
    ends := ends.push <| match blocks[i].exit with
      | .jump l | .fall l => goto l
      | .branch t f => #[.pushLabel t, .op .jumpi] ++ goto f
      | .halt o => #[.op o]
      | .call e b t g => #[.call e b t g]
      | .leave => #[.leave]
  let targets := ends.foldl (init := ({} : Std.HashSet Label)) fun s e =>
    e.foldl (init := s) fun s i =>
      match i with
      | .pushLabel l => s.insert l
      | .call e b _ _ => (s.insert e).insert b
      | _ => s
  let mut out := #[]
  for (b, e) in blocks.zip ends do
    if targets.contains b.label then out := out.push (.label b.label)
    out := out ++ b.body.map Item.instr ++ e
  return out

/-- The bytes of the code of blocks, or more than any code has when it does
not lay out. -/
def blocksBytes (blocks : Array Block) : Nat :=
  match Evm.codeSize (toCode blocks) with
  | .ok n => n
  | .error _ => 1 <<< 32

end Omegyu.Compile.Assembly
