import Omegyu.Lang.Placement
import Omegyu.Logic.Layout

/-!
# Relative positions of record fields

A projection follows two product components per field, skipping the gap
before it. The offset adds to the enclosing base before the first hash.
Consequently this law also applies when a member itself contains mappings.

Mutation checked in an isolated module: making the gap one slot longer
in `recordFrom` breaks both cases of `trace_from`, used by `trace_record`.
-/

namespace Omegyu.Layout

/-- The product path to the member at a physical index. -/
def into : Nat → List Step → List Step
  | 0, path => .snd :: .fst :: path
  | i + 1, path => .snd :: .snd :: into i path

theorem trace_from {p : Placed} (path : List Step) (o : Nat) {ps : List Placed}
    (ordered : ps.Pairwise (fun a b => a.stop ≤ b.base)) {i start : Nat}
    (lower : ∀ q ∈ ps, start ≤ q.base) (get : ps[i]? = some p) :
    Slot.shift start ((recordFrom start ps).trace (into i path) o) =
      Slot.shift p.base (p.decl.shape.trace path o) := by
  induction ps generalizing i start with
  | nil => simp at get
  | cons q qs ih =>
    have le := lower q (by simp)
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp ordered
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at get
      subst p
      simp only [recordFrom, into, Shape.trace, Shape.span, Slot.shift_shift,
        Nat.add_sub_of_le le]
    | succ i =>
      rw [List.getElem?_cons_succ] at get
      simp only [recordFrom, into, Shape.trace, Shape.span, Slot.shift_shift,
        ← Nat.add_assoc, Nat.add_sub_of_le le]
      exact ih rest before get

/-- A field's own position and the enclosing base are added exactly once. -/
theorem trace_record (l : Layout) (ordered : l.placed.Pairwise (fun a b => a.stop ≤ b.base))
    {p : Placed} {i : Nat} (get : l.placed[i]? = some p) (base : Nat)
    (path : List Step) (o : Nat) :
    Slot.shift base ((l.record ordered).trace (into i path) o) =
      Slot.shift (base + p.base) (p.decl.shape.trace path o) := by
  have h := trace_from path o ordered (start := 0) (fun _ _ => Nat.zero_le _) get
  rw [Slot.shift_zero] at h
  rw [record, h, Slot.shift_shift]

end Omegyu.Layout
