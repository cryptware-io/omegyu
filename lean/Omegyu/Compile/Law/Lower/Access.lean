import Omegyu.Compile.Law.Lower.Spec
import Omegyu.Logic.StorageScope

/-!
# Computing the locations required by a source access

The indexing pass only needs addresses. Each list of traces carries the
proof that it enumerates exactly the live words of its storage image,
including the payloads below any number of dynamic headers.
-/

namespace Omegyu

open Compile.Sim

namespace Compile.Sim.Image

structure Traces (image : Image) where
  cells : List Slot.Trace
  member : ∀ t, t ∈ cells ↔ ∃ w, image t w

namespace Traces

def words (ws : List U256) : Traces (row ws) where
  cells := (List.range ws.length).map ([], ·)
  member := by
    rintro ⟨hs, n⟩
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq, row]
    constructor
    · rintro ⟨i, hi, rfl, rfl⟩
      exact ⟨_, rfl, List.getElem?_eq_getElem hi⟩
    · rintro ⟨w, rfl, h⟩
      exact ⟨n, (List.getElem?_eq_some_iff.mp h).choose, rfl, rfl⟩

private def combine {a b : Image} (left : Traces a) (move : Slot.Trace → Slot.Trace)
    (right : Traces b) : Traces (fun t w => a t w ∨ ∃ u, t = move u ∧ b u w) where
  cells := left.cells ++ right.cells.map move
  member := by
    intro t
    simp only [List.mem_append, List.mem_map, left.member, right.member]
    constructor
    · rintro (⟨w, x⟩ | ⟨u, ⟨w, y⟩, rfl⟩)
      · exact ⟨w, .inl x⟩
      · exact ⟨w, .inr ⟨u, rfl, y⟩⟩
    · rintro ⟨w, x | ⟨u, rfl, y⟩⟩
      · exact .inl ⟨w, x⟩
      · exact .inr ⟨u, ⟨w, y⟩, rfl⟩

def append {a b : Image} (left : Traces a) (stride : Nat) (right : Traces b) :
    Traces (pair a stride b) :=
  combine left (Slot.shift stride) right

def buffer {a : Image} (h : U256) (body : Traces a) : Traces (header h a) :=
  combine (words [h]) (fun t => (⟨[], 0⟩ :: t.1, t.2)) body

def sequence {α : Type} {one : α → Image} (stride : Nat) (xs : List α)
    (each : ∀ x, Traces (one x)) : Traces (many stride one xs) where
  cells := xs.zipIdx.flatMap fun (x, i) => (each x).cells.map (Slot.shift (i * stride))
  member := by
    intro t
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨x, i⟩, atIndex, found⟩
      have item : xs[i]? = some x := List.mem_zipIdx_iff_getElem?.mp atIndex
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp item
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp found
      obtain ⟨w, holds⟩ := (each _).member u |>.mp hu
      exact ⟨w, i, hi, u, rfl, holds⟩
    · rintro ⟨w, i, hi, u, rfl, holds⟩
      exact ⟨(xs[i], i), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi),
        List.mem_map.mpr ⟨u, ((each _).member u).mpr ⟨w, holds⟩, rfl⟩⟩

def bytes (xs : List UInt8) : Traces (text xs) := by
  unfold text
  split
  · exact words _
  · exact buffer _ (words _)

end Traces
end Compile.Sim.Image

open Compile.Sim.Image (Traces)

mutual
def Ty.live : (τ : Ty) → (x : τ.denote) → Traces (τ.image x)
  | .string, xs | .bytes, xs => Traces.bytes xs
  | .array a, xs => Traces.buffer _ (Traces.sequence a.size xs a.live)
  | .tuple ts _, xs => by
    rw [Ty.image]
    split
    · exact Values.live ts xs
    · exact Traces.words _
  | .vector a _ _, xs => by
    rw [Ty.image]
    split
    · exact Traces.sequence a.size xs.1 a.live
    · exact Traces.words _
  | .sum ts _ _, x => by
    rw [Ty.image]
    split
    · exact (Traces.words _).append _ (Values.live ts (Choice.spread ts x))
    · exact Traces.words _
  | .uint _, _ | .int _, _ | .fixed _, _ | .wide _, _ | .bool, _ | .address, _ =>
    Traces.words _

def Values.live : (ts : List Ty) → (xs : Values ts) → Traces (Values.image ts xs)
  | [], _ => Traces.words []
  | t :: ts, (x, xs) => (t.live x).append t.size (Values.live ts xs)
end

namespace Compile.Sim

/-- Static words never pass through a hash and require no footprint entry. -/
def locations (l : Layout) (r : Region) (name : String) (path : List Step)
    (τ : Ty) (x : τ.denote) : List Slot.Access :=
  l.placed.flatMap fun p =>
    if p.decl.region = r ∧ p.decl.name = name then
      (τ.live x).cells.flatMap fun t => Slot.accesses keccakWords p (Slot.extend (p.trace path 0) t)
    else []

theorem places_iff {l : Layout} {used : Slot.Footprint} {r : Region} {name : String}
    {path : List Step} {τ : Ty} {x : τ.denote} :
    Places l used r name path τ x ↔
      ∀ a ∈ locations l r name path τ x, used a.region a.input a.offset := by
  constructor
  · intro placed a mem
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp mem
    split at h
    · rename_i eq
      obtain ⟨t, ht, found⟩ := List.mem_flatMap.mp h
      obtain ⟨w, hw⟩ := ((τ.live x).member t).mp ht
      have tracked := placed p hp eq.1 eq.2 t w hw
      exact (Slot.visit_spec keccakWords _ _ used _ _).2.mpr tracked a found
    · contradiction
  · intro cover p hp reg named t w hw
    apply (Slot.visit_spec keccakWords _ _ used _ _).2.mp
    intro a mem
    apply cover
    apply List.mem_flatMap.mpr
    refine ⟨p, hp, ?_⟩
    rw [ite_eq_left ⟨reg, named⟩]
    exact List.mem_flatMap.mpr ⟨t, ((τ.live x).member t).mpr ⟨w, hw⟩, mem⟩

end Compile.Sim
end Omegyu
