import Omegyu.Compile.Law.Lower.Container
import Omegyu.Logic.StorageWindow

/-!
# The ranges exposed by list counts

A single count update can make many indices live without touching the
elements. Resolve the list header at the actual path, then reserve the
whole range of offsets allowed by that count. Use natural arithmetic
for extents, including when they exceed the EVM address space.
-/

namespace Omegyu

theorem Placed.slot_item {p : Placed} {e : Shape} {path : List Step}
    (found : p.decl.shape.container path = some (.list e))
    (hash : List U256 → U256) (i : U256) (word : Nat) :
    p.slot hash (path ++ [.item i]) word =
      hash [p.slot hash path 0] + BitVec.ofNat 256 (i.toNat * e.span + word) := by
  simp only [Placed.slot, Placed.trace, Slot.of_eq_reach, Shape.container_trace found,
    Slot.reach_extend, Shape.trace, Shape.trace_nil, Slot.reach_hop]
  rfl

namespace Slot.Window

def list (p : Placed) (path : List Step) (element : Shape) (count : U256) : Window :=
  ⟨p.decl.region, [p.slot Compile.keccakWords path 0], count.toNat * element.span⟩

def Within (used : Footprint) (w : Window) : Prop :=
  ∀ i < w.size, used w.region w.input i

/-- Every word of every enabled element falls in the reservation,
including the header of an inner collection. -/
theorem Within.item {p : Placed} {path : List Step} {e : Shape} {count i : U256}
    {used : Footprint} (mem : Within used (list p path e count)) (live : i < count)
    {word : Nat} (inside : word < e.span) :
    used p.decl.region [p.slot Compile.keccakWords path 0] (i.toNat * e.span + word) := by
  apply mem
  have step := Nat.mul_le_mul_right e.span (Nat.succ_le_of_lt (BitVec.lt_def.mp live))
  rw [Nat.succ_mul] at step
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) step

end Slot.Window

namespace Compile.Sim

/-- Applicable to both loads and stores, including the implicit reads
inserted by `Path.protect`. Each live raw element has its entire stride. -/
def counts (l : Layout) (r : Region) (name : String) (path : List Step) :
    (τ : Ty) → τ.denote → List Slot.Window
  | .uint _, x => l.placed.flatMap fun p =>
    if p.decl.region = r ∧ p.decl.name = name then
      match p.decl.shape.container path with
      | some (.list e) => [.list p path e (x.setWidth 256)]
      | _ => []
    else []
  | _, _ => []

theorem count_mem {l : Layout} {p : Placed} (mem : p ∈ l.placed)
    {e : Shape} {way : Path Ty.denote p.decl.shape (.list e)}
    {ctx : Context} {path : List Step} (resolved : way.eval ctx = .ok path) (count : U256) :
    Slot.Window.list p path e count ∈ counts l p.decl.region p.decl.name path .u256 count := by
  simp only [counts, List.mem_flatMap]
  refine ⟨p, mem, ?_⟩
  have same := Shape.container_eval (by intro bad; cases bad) resolved
  simp [same]

end Compile.Sim
end Omegyu
