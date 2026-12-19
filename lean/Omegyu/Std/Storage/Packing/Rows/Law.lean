import Omegyu.Std.Storage.Packing.Sequence.Law
import Omegyu.Std.Storage.Packing.Generic.Projection.Law

/-!
# Addressable list and array elements

The index used to bind a record must agree with the quotient and
remainder used by the host decoder. These laws allow any region and
any number of enclosing mappings and arrays.
-/

namespace Omegyu.Std.Packing

variable {α : Type} {σ : Shape} {S : (Ty → Type) → Type}

/-- Indexing a shareable mutable record retains the original handle. -/
theorem Entries.of_record [Storable α σ S] (b : Binding α S)
    (mutable : Storable.inlineValue (α := α) = none)
    (binding : Storable.members (α := α) = some b) (h : Lane.Shareable (layout b.ty)) :
    Entries.of α = Entries.rows b ⟨Lane.of _ h, layout_total _⟩ := by
  unfold Entries.of
  rw [mutable, binding]
  simp only
  rw [dite_eq_left h]

namespace Rows

open Sequence

variable (b : Binding α S) (lane : Lane.Total b.ty) (p : Base) (s : State)

theorem list_view :
    letI := (Entries.rows b lane).list
    s.as (List α) p = (contents lane.toLane p s).map b.decode := by
  change (lane.decode (s.view p)).map b.decode = _
  rw [decode_view]

theorem array_view :
    letI := (Entries.rows b lane).array
    s.as (Array α) p = ((contents lane.toLane p s).map b.decode).toArray := by
  change ((lane.decode (s.view p)).map b.decode).toArray = _
  rw [decode_view]

/-- The handle installed by the instance is bound to the packed word
selected by the sequence and to the original logical index. -/
theorem item_bound {V : Ty → Type} (base : Ref V (.list (.value .u256))) (i : Expr V .u256) :
    letI := (Entries.rows b lane).array
    (Storable.store (Array α) base).item i =
      b.bind (.lane lane i (base.item (lane.index i))) := rfl

variable {ι : Operand} {t ρ τ : Ty} {l : Lane.Total t} {a : Rows Ty.denote l S}
  {c : Context} {p s} {i : Expr Ty.denote .u256} {j : U256}

theorem at_run (base : a.data.base.eval c = .ok p) (idx : i.eval c = .ok j)
    (below : j.toNat < (contents l.toLane p s).length) (k : S Ty.denote → Stmt Ty.denote ι ρ) :
    (a.at i ρ k).run c s = (k (a.item (.var j))).run c s :=
  Sequence.at_run base idx below (fun e => k (a.bind e.focus))

theorem at_outOfRange (base : a.data.base.eval c = .ok p) (idx : i.eval c = .ok j)
    (above : (contents l.toLane p s).length ≤ j.toNat) (k : S Ty.denote → Stmt Ty.denote ι ρ) :
    (a.at i ρ k).run c s = .error (.panic 0x32) :=
  Sequence.at_outOfRange base idx above (fun e => k (a.bind e.focus))

section

open Generic

variable {β : Type}

/-- Checked indexing supplies the field handle only in bounds. Every
write through it preserves the length and all other decoded rows. -/
def Members (lane : Lane.Total t) (items : β → List α) (member : Binding.Law α S) :
    Binding.Law β (fun V => Rows V lane S) :=
  fun c rows get keep => ∀ ⦃i : Expr Ty.denote .u256⦄ ⦃j : U256⦄, i.eval c = .ok j →
    (∀ (ι : Operand) (s : State) (ρ : Ty) (k : S Ty.denote → Stmt Ty.denote ι ρ),
      (rows.at i ρ k).run c s =
        if j.toNat < (items (get s)).length then (k (rows.item (.var j))).run c s
        else .error (.panic 0x32)) ∧
    ∃ observe : State → α,
      (∀ (s : State) (h : j.toNat < (items (get s)).length),
        (items (get s))[j.toNat] = observe s) ∧
      member c (rows.item (.var j)) observe (fun s u =>
        keep s u ∧ items (get u) = (items (get s)).set j.toNat (observe u))

/-- One interpretation for lists, arrays and other lossless views.
The binding law can itself describe nested member projections. -/
theorem access {b : Binding α S} {member : Binding.Law α S} (law : b.Satisfies member)
    (lane : Lane.Total b.ty) (collect : List α → β) (items : β → List α)
    (roundtrip : ∀ xs, items (collect xs) = xs) :
    Implements (σ := .list (.value .u256)) (collect ∘ (Entries.rows b lane).read)
      (Entries.rows b lane).store (Members lane items member) State.Kept := by
  intro c r p base R weaken
  let rows : Rows Ty.denote lane S := (Entries.rows b lane).store r
  change Members lane items member c rows (fun s => collect ((lane.decode (s.view p)).map b.decode)) R
  simp only [Members, roundtrip, decode_view, List.length_map]
  intro i j idx
  constructor
  · intro ι s ρ k
    split
    · next h => exact at_run (a := rows) base idx h k
    · next h => exact at_outOfRange (a := rows) base idx (Nat.le_of_not_gt h) k
  refine ⟨fun s => b.decode (value lane.toLane p s j.toNat), ?_, ?_⟩
  · intro s h
    simp only [List.getElem_map, get_contents]
  · have resolved : (r.item (lane.index (.var j))).eval c =
        .ok (bucket lane.toLane p j.toNat) := by
      obtain ⟨path, found, rfl⟩ := Ref.eval_ok base
      simp only [Ref.eval, Ref.item, Path.eval, found, lane.index_eval
        (i := .var j) (j := j) (c := c) rfl, bucket, Place.item]
      rfl
    apply law (Focus.lane_models lane _ (i := .var j) (j := j) rfl) resolved
    intro s u rest kept
    have frame : Sequence.Frame lane.toLane p j.toNat s u := ⟨kept, rest⟩
    refine ⟨weaken _ _ (kept.lift (p.within_item _)), ?_⟩
    rw [frame.contents_set j.isLt, List.map_set]

end

theorem grow_run (base : a.data.base.eval c = .ok p)
    (room : (s.get p.count).toNat + 1 < 2 ^ 256) (k : S Ty.denote → Stmt Ty.denote ι ρ) :
    (a.grow ρ k).run c s =
      (k (a.item (.var (s.get p.count)))).run c (s.set p.count (s.get p.count + 1)) :=
  Sequence.grow_run base room (fun e => k (a.bind e.focus))

theorem fold_run (base : a.data.base.eval c = .ok p) {init : Expr Ty.denote τ} {v : τ.denote}
    (hinit : init.eval c = .ok v)
    {body : S Ty.denote → Expr Ty.denote τ → Code Ty.denote ι (Expr Ty.denote τ)}
    (f : τ.denote → Nat → τ.denote)
    (step : ∀ (i : Nat) (acc : τ.denote), i < (s.get p.count).toNat →
      (body (a.item (.var (BitVec.ofNat 256 i))) (.var acc)).toStmt.run c s = .ok (f acc i, s))
    (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
    (a.fold init body ρ k).run c s =
      (k (.var ((List.range (s.get p.count).toNat).foldl f v))).run c s :=
  Sequence.fold_run base hinit (body := fun e => body (a.bind e.focus)) f step k

end Rows
end Omegyu.Std.Packing
