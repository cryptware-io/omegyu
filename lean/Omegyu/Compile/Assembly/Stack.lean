import Omegyu.Compile.Assembly.Block

/-!
# Stack heights

The lowest and the highest stack each block is entered with, counted from
the empty stack the code starts with, through the jumps and falls that
reach it.  Code is optimised only when no path takes a word the stack does
not hold or holds more than 1024: then a rewrite that keeps what a block
leaves, and rises no higher than the room the heights leave, keeps every
path within the stack.

A procedure is entered from each call with the address it returns to on
top, and a call's return is reached with the words the procedure takes
replaced by those it leaves, as the emitter's convention has it: a return
carries no height of its own.
-/

namespace Omegyu.Compile.Assembly

open Omegyu.Evm (Op Label)

/-- The most words of the stack, after which an instruction fails. -/
def stackItems : Nat := 1024

/-- What a block does to the stack from its entry: the lowest it reaches,
counting the words an instruction takes, the highest, counting the label a
jump pushes, and the change of height to its exit's targets. -/
structure Reach where
  lowest : Int
  highest : Int
  change : Int

/-- What a block does to the stack. -/
def reach (b : Block) : Reach := Id.run do
  let mut height : Int := 0
  let mut lowest : Int := 0
  let mut highest : Int := 0
  for i in b.body do
    let (pops, pushes) := i.effect
    lowest := min lowest (height - pops)
    height := height - pops + pushes
    highest := max highest height
  match b.exit with
  | .jump _ => return ⟨lowest, max highest (height + 1), height⟩
  | .fall _ => return ⟨lowest, highest, height⟩
  | .branch _ _ => return ⟨min lowest (height - 1), max highest (height + 1), height - 1⟩
  | .halt o => return ⟨min lowest (height - (stackEffect o).1), highest, height⟩
  | .call .. => return ⟨lowest, max highest (height + 2), height⟩
  | .leave => return ⟨min lowest (height - 1), highest, height - 1⟩

/-- Each label an exit goes to, with the change of height from the entry
of its block, which `change` gives for a jump: a procedure is entered with
the address it returns to pushed, and returns with the words it takes
replaced by those it leaves. -/
def Exit.changes (exit : Exit) (change : Int) : List (Label × Int) :=
  match exit with
  | .call e b takes leaves => [(e, change + 1), (b, change - takes + leaves)]
  | exit => exit.targets.map (·, change)

/-- The lowest and highest stack each block that the entry reaches is
entered with, or `none` when a path may take a word the stack does not
hold or hold more than 1024 words. -/
def heights (blocks : Array Block) : Option (Std.HashMap Label (Nat × Nat)) := do
  let index : Std.HashMap Label Nat :=
    (blocks.zipIdx).foldl (fun m (b, i) => m.insert b.label i) {}
  let first ← blocks[0]?
  let mut ranges : Std.HashMap Label (Int × Int) := ({} : Std.HashMap Label (Int × Int)).insert
    first.label (0, 0)
  let mut todo := [first.label]
  -- Each visit but the first widens a range, which stays within the stack.
  for _ in [0:(2 * stackItems + 2) * (blocks.size + 1)] do
    match todo with
    | [] => break
    | l :: rest =>
      todo := rest
      let b ← blocks[← index[l]?]?
      let (lo, hi) ← ranges[l]?
      let r := reach b
      guard (lo + r.lowest ≥ 0 && hi + r.highest ≤ stackItems)
      for (t, change) in b.exit.changes r.change do
        let (lo', hi') := (lo + change, hi + change)
        let widened := match ranges[t]? with
          | none => some (lo', hi')
          | some (a, z) => if lo' < a || hi' > z then some (min a lo', max z hi') else none
        if let some range := widened then
          ranges := ranges.insert t range
          todo := t :: todo
  guard todo.isEmpty
  return ranges.fold (fun m l (lo, hi) => m.insert l (lo.toNat, hi.toNat)) {}

end Omegyu.Compile.Assembly
