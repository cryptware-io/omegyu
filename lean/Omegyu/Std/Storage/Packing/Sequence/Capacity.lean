import Omegyu.Std.Storage.Packing.Indexed.Capacity
import Omegyu.Std.Storage.Packing.Layout.Size
import Omegyu.Std.Storage.Packing.Generic.Extent
import Omegyu.Std.Storage.Packing.Rows.Law

/-!
# Slot budgets of derived lists and arrays

Compare the physical description selected by the storage instance
with legal placements of the source elements. Independent roots
retain their own layouts. A shared record uses its binding's type.
-/

namespace Omegyu.Std.Packing

variable {α : Type} {t : Ty} {σ : Shape} {S : (Ty → Type) → Type}

/-- Read a data budget from the two sequence descriptions emitted
by the library. Neither count slots nor out-of-line data are included. -/
inductive Covers : {s : Shape} → StorageInfo (.list s) → Nat → Nat → Prop where
  | whole {s : Shape} {info : StorageInfo s} {n k : Nat} (room : n * s.span ≤ k) :
      Covers (.list info) n k
  | shared {t : Ty} {bits n k : Nat} (room : n ≤ k * (256 / bits)) :
      Covers (.packedList t bits) n k

theorem Covers.whole_iff {info : StorageInfo σ} {n k : Nat} :
    Covers (.list info) n k ↔ n * σ.span ≤ k :=
  ⟨fun h => by cases h; assumption, whole⟩

theorem Covers.shared_iff {bits n k : Nat} :
    Covers (.packedList t bits) n k ↔ n ≤ k * (256 / bits) :=
  ⟨fun h => by cases h; assumption, shared⟩

theorem Indexed.covers (f : Indexed t) (n k : Nat) :
    Covers f.info n k ↔ f.dataWords n ≤ k := by
  cases f with
  | shared l => rw [info, Covers.shared_iff, shared_words]; rfl
  | whole r => rw [info, Covers.whole_iff, whole_words]

namespace Entries

variable [Storable α σ S]

/-- Both independent and compact elements satisfy the same bound
when the dedicated image has the size of the packed value. -/
theorem separate_capacity {info : StorageInfo σ} (t : Ty)
    (separate : ¬ Lane.Shareable (layout t)) (size : σ.span = (layout t).storage.size)
    (n k : Nat) :
    Covers (.list info) n k ↔ (Request.ofType t).Batch (layout t).side n k := by
  rw [Covers.whole_iff, size]
  exact (Request.Batch.whole_iff (layout_tight t) separate (layout_storage_le_iff t)).symm

/-- All three representation choices for an inline value attain
exactly the possible budgets for the declared order and side heads. -/
theorem value_capacity {decode : t.denote → α}
    (value : Storable.inlineValue (α := α) = some ⟨t, decode⟩) (n k : Nat) :
    Covers (of α).info n k ↔ (Request.ofType t).Batch (layout t).side n k := by
  unfold of
  rw [value]
  dsimp only
  by_cases share : Lane.Shareable (layout t)
  · rw [dite_eq_left share]
    exact ((Indexed.shared (Lane.of _ share)).covers n k).trans
      (Lane.of_capacity share (layout_tight t) n k)
  · rw [dite_eq_right share]
    by_cases keep :
        (σ.beq (.value t) && decide (σ.span ≤ (layout t).storage.size) && !improves t) = true
    · rw [ite_eq_left keep]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at keep
      have le : σ.span = t.size := Generic.span_of_beq keep.1.1
      rw [direct]
      exact separate_capacity t share
        (Nat.le_antisymm keep.1.2 (by rw [le]; exact layout_storage_le t)) n k
    · rw [ite_eq_right keep, cells]
      exact separate_capacity t share (Change.finish_size (layout t) (Change.ofType t)) n k

/-- A writable record bound to a lane has the same capacity as a
copied value with that layout, including the last partial word. -/
theorem row_capacity (b : Binding α S)
    (mutable : Storable.inlineValue (α := α) = none)
    (binding : Storable.members (α := α) = some b)
    (share : Lane.Shareable (layout b.ty)) (n k : Nat) :
    Covers (of α).info n k ↔ (Request.ofType b.ty).Batch (layout b.ty).side n k := by
  rw [of_record b mutable binding share]
  exact ((Indexed.shared (Lane.of _ share)).covers n k).trans
    (Lane.of_capacity share (layout_tight b.ty) n k)

/-- Independently addressed elements retain their entire chosen shape,
including any reserved gaps. No specific element type is required. -/
theorem independent_capacity
    (mutable : Storable.inlineValue (α := α) = none)
    (separate : ∀ b, Storable.members (α := α) = some b → ¬ Lane.Shareable (layout b.ty))
    (n k : Nat) : Covers (of α).info n k ↔ n * σ.span ≤ k := by
  unfold of
  rw [mutable]
  cases h : Storable.members (α := α) with
  | none => exact Covers.whole_iff
  | some b =>
    dsimp only
    rw [dite_eq_right (separate b h)]
    exact Covers.whole_iff

end Entries
end Omegyu.Std.Packing
