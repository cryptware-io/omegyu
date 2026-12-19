import Omegyu.Std.Data.List.Law
import Omegyu.Std.Storage.Packing.Lane.Law

/-!
# Logical elements of a packed sequence

All laws start at an arbitrary resolved list base. Its root, region
and path through arrays, records and mappings are unrestricted. Only
the final index is split into a word index and a position in that word.

Mutations rejected in isolation on 2026-12-15

* Discarding the children at an outer level breaks `of_array` and
  `of_list`. Capping sharing at 64 bits breaks `of_small`.
* Decoding the word at the remainder breaks `decode_view`. Reversing
  the result breaks `array_view`. Substituting an empty word on load
  or update breaks `load_run` or `set_run`.
* Admitting the count breaks `at_outOfRange`. A double increment
  breaks `grow_run`. Appending zero breaks `push_run`. Retaining the
  last element breaks `pop_run`, even past the new length.
* Reusing index zero breaks `fold_run`. Omitting the append breaks
  `toArray_run`.
* On independently addressed children, using only index zero breaks
  `Listing.direct_item`, `Listing.at_run` and `Listing.fold_run` in
  their respective mutations. Returning an existing element instead
  of growing breaks `Listing.grow_run`.
-/

namespace Omegyu.Std.Packing.Entries

variable {α : Type} {σ S} [Storable α σ S]

/-- Every outer collection retains the complete element layout, regardless
of the element's own representation. These equalities include the handle,
the state decoder and the exported physical description. -/
theorem of_array : of (Array α) = direct (Array α) := rfl

theorem of_list : of (List α) = direct (List α) := rfl

/-- An element whose complete image occupies at most half a word
is packed at its actual width. No extra alignment is introduced. -/
theorem of_small {t : Ty} {decode : t.denote → α}
    (inline : Storable.inlineValue (α := α) = some ⟨t, decode⟩)
    (pos : 0 < (layout t).stop 0) (small : (layout t).stop 0 ≤ 128)
    (empty : Image.empty (layout t).side = true) :
    of α = packed ⟨Lane.of (layout t) ⟨pos, small, empty⟩, layout_total t⟩ decode := by
  unfold of
  rw [inline]
  simp [Lane.Shareable, pos, small, empty]

/-- If sharing a word is impossible and the complete image saves a
slot, the whole image becomes the stride. -/
theorem of_smaller_image {t : Ty} {decode : t.denote → α}
    (inline : Storable.inlineValue (α := α) = some ⟨t, decode⟩)
    (separate : 128 < (layout t).stop 0 ∨ Image.empty (layout t).side = false)
    (smaller : (layout t).storage.size < σ.span) :
    of α = cells (representation t) decode := by
  unfold of
  rw [inline]
  rcases separate with wide | side
  · simp [Lane.Shareable, Nat.not_le_of_gt wide, Nat.not_le_of_gt smaller]
  · simp [Lane.Shareable, side, Nat.not_le_of_gt smaller]

end Omegyu.Std.Packing.Entries

namespace Omegyu.Std.Packing.Sequence

open Omegyu.Std.List

abbrev Base := Place (.list (.value .u256))

section

variable {t : Ty} (l : Lane t) (p : Base) (s : State)

def bucket (i : Nat) : Place (.value .u256) :=
  p.item (BitVec.ofNat 256 (i / l.perWord))

theorem bucket_path_ne {i j : Nat} (hi : i < 2 ^ 256) (hj : j < 2 ^ 256)
    (same : j / l.perWord ≠ i / l.perWord) :
    (bucket l p j).path ≠ (bucket l p i).path := by
  intro conflict
  have eq := List.append_cancel_left (as := p.path) conflict
  simp only [List.cons.injEq, Step.item.injEq, and_true] at eq
  apply same
  have H := congrArg BitVec.toNat eq
  simpa only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hj)] using H

def value (i : Nat) : t.denote :=
  l.read i (s.get (bucket l p i))

def contents : List t.denote :=
  (List.range (s.get p.count).toNat).map (value l p s)

theorem length_contents : (contents l p s).length = (s.get p.count).toNat := by
  simp [contents]

theorem get_contents (i : Nat) (hi : i < (contents l p s).length) :
    (contents l p s)[i] = value l p s i := by
  simp [contents]

/-- The state decoder addresses the same words as the executable path. -/
theorem decode_view : l.decode (s.view p) = contents l p s := by
  rw [Std.List.view_eq_contents]
  simp only [Lane.decode, contents, Std.List.contents, List.length_map, List.length_range]
  apply List.map_congr_left
  intro i hi
  have bound := Nat.lt_of_le_of_lt (Nat.div_le_self i l.perWord) (List.mem_range.mp hi)
  simp [value, bucket, Std.List.value, bound]

end

variable {t : Ty} (l : Lane.Total t) (p : Base) (s : State)

theorem list_view {α : Type} (decode : t.denote → α) :
    letI := (Entries.packed l decode).list
    s.as (List α) p = (contents l.toLane p s).map decode := by
  change (l.decode (s.view p)).map decode = _
  rw [decode_view]

theorem array_view {α : Type} (decode : t.denote → α) :
    letI := (Entries.packed l decode).array
    s.as (Array α) p = ((contents l.toLane p s).map decode).toArray := by
  change ((l.decode (s.view p)).map decode).toArray = _
  rw [decode_view]

def write (i : Nat) (x : t.denote) : State :=
  s.set (bucket l.toLane p i) (l.put i (s.get (bucket l.toLane p i)) x)

theorem value_count (n : U256) (i : Nat) :
    value l.toLane p (s.set p.count n) i = value l.toLane p s i := by
  unfold value
  rw [State.get_set_of_path_ne _ _ (by simp [bucket, Place.item, Place.count])]

theorem kept (i : Nat) (x : t.denote) : State.Kept p s (write l p s i x) :=
  State.kept_write p s (List.prefix_append _ _) .u256 _

/-- Updating part of one row may change its image. It must keep the
other lanes of that word and the state outside the word. -/
structure Frame {t : Ty} (lane : Lane t) (base : Base) (i : Nat) (before after : State) : Prop where
  kept : State.Kept (bucket lane base i) before after
  other : ∀ j, i % lane.perWord ≠ j % lane.perWord →
    lane.read j (after.get (bucket lane base i)) = lane.read j (before.get (bucket lane base i))

namespace Frame

variable {lane : Lane t} {p s u} {i : Nat}

theorem count (frame : Frame lane p i s u) : u.get p.count = s.get p.count := by
  apply frame.kept.places
  intro inside
  have := inside.2.2.length_le
  simp [bucket, Place.item, Place.count] at this
  omega

/-- Distinct logical positions have different quotients or remainders.
The quotient fits in the index word for every representable position. -/
theorem value_other (frame : Frame lane p i s u) {j : Nat}
    (hi : i < 2 ^ 256) (hj : j < 2 ^ 256) (ne : i ≠ j) :
    value lane p u j = value lane p s j := by
  unfold value
  by_cases same : j / lane.perWord = i / lane.perWord
  · have eq : bucket lane p j = bucket lane p i := by simp [bucket, same]
    rw [eq]
    apply frame.other
    intro low
    apply ne
    have a := Nat.mod_add_div i lane.perWord
    have b := Nat.mod_add_div j lane.perWord
    rw [same, ← low] at b
    exact a.symm.trans b
  · rw [frame.kept.places]
    intro inside
    apply bucket_path_ne lane p hi hj same
    exact (inside.2.2.eq_of_length (by simp [bucket, Place.item])).symm

theorem contents_set (frame : Frame lane p i s u) (hi : i < 2 ^ 256) :
    contents lane p u = (contents lane p s).set i (value lane p u i) := by
  apply List.ext_getElem
  · rw [List.length_set, length_contents, length_contents, frame.count]
  · intro j left right
    have small : j < 2 ^ 256 := by
      rw [List.length_set, length_contents] at right
      exact Nat.lt_trans right (BitVec.isLt _)
    rw [List.getElem_set, get_contents, get_contents]
    split
    · next h => rw [h]
    · next h => exact frame.value_other hi small h

end Frame

private theorem get_write (i : Nat) (x : t.denote) :
    (write l p s i x).get (bucket l.toLane p i) = l.put i (s.get (bucket l.toLane p i)) x :=
  State.read_write_same _ _ _ _ _ _ trivial

theorem frame_write (i : Nat) (x : t.denote) : Frame l.toLane p i s (write l p s i x) where
  kept := State.kept_write _ _ (List.prefix_refl _) _ _
  other := by
    intro j ne
    rw [get_write]
    exact l.read_other ne _ _

theorem count_write (i : Nat) (x : t.denote) :
    (write l p s i x).get p.count = s.get p.count :=
  (frame_write l p s i x).count

theorem value_write {i j : Nat} (hi : i < 2 ^ 256) (hj : j < 2 ^ 256) (x : t.denote) :
    value l.toLane p (write l p s i x) j = if i = j then x else value l.toLane p s j := by
  split
  · next h =>
    subst j
    unfold value
    rw [get_write]
    exact l.read_put _ _ _ (l.total x)
  · next h => exact (frame_write l p s i x).value_other hi hj h

theorem contents_write {i : Nat} (hi : i < 2 ^ 256) (x : t.denote) :
    contents l.toLane p (write l p s i x) = (contents l.toLane p s).set i x := by
  rw [(frame_write l p s i x).contents_set hi, value_write _ _ _ hi hi, ite_eq_left rfl]

variable {p s l} {c : Context} {a : Sequence Ty.denote l} {ι : Operand} {ρ σ : Ty}
    {i : Expr Ty.denote .u256} {j : U256} {e : Expr Ty.denote t} {x : t.denote}

theorem load_run (base : a.base.eval c = .ok p) (idx : i.eval c = .ok j)
    (k : Expr Ty.denote t → Stmt Ty.denote ι ρ) :
    ((a.item i).load ρ k).run c s = (k (.var (value l.toLane p s j.toNat))).run c s := by
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
  have read (word : U256) := l.extract_eval (w := .var word) (word := word) idx rfl
  simp only [Element.load, item, value, bucket, evm_simp, resolved, l.index_eval idx, read]

theorem set_run (base : a.base.eval c = .ok p) (idx : i.eval c = .ok j)
    (arg : e.eval c = .ok x) (k : Unit → Stmt Ty.denote ι ρ) :
    ((a.item i).set e ρ k).run c s = (k ()).run c (write l p s j.toNat x) := by
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
  have put (word : U256) := l.replace_eval (w := .var word) (word := word) idx rfl
    (e := .var x) (x := x) rfl (l.total x)
  simp only [Element.set, item, write, bucket, evm_simp, resolved, l.index_eval idx, arg, put]

theorem at_run (base : a.base.eval c = .ok p) (idx : i.eval c = .ok j)
    (below : j.toNat < (contents l.toLane p s).length) (k : Element Ty.denote l → Stmt Ty.denote ι ρ) :
    (a.at i ρ k).run c s = (k (a.item (.var j))).run c s := by
  have lt : j < s.get p.count := by rw [BitVec.lt_def, ← length_contents l.toLane]; exact below
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
  simp only [State.get, Place.count] at lt
  simp only [Sequence.at, length, Ref.length, evm_simp, resolved, idx, lt, decide_true, ite_true]

theorem at_outOfRange (base : a.base.eval c = .ok p) (idx : i.eval c = .ok j)
    (above : (contents l.toLane p s).length ≤ j.toNat) (k : Element Ty.denote l → Stmt Ty.denote ι ρ) :
    (a.at i ρ k).run c s = .error (.panic 0x32) := by
  rw [length_contents] at above
  have ge : ¬j < s.get p.count := BitVec.not_lt.mpr (BitVec.le_def.mpr above)
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
  simp only [State.get, Place.count] at ge
  simp only [Sequence.at, length, Ref.length, evm_simp, resolved, idx, ge, decide_false,
    Bool.false_eq_true, ite_false]
  rfl

theorem getAt_run (base : a.base.eval c = .ok p) (idx : i.eval c = .ok j)
    (below : j.toNat < (contents l.toLane p s).length) (k : Expr Ty.denote t → Stmt Ty.denote ι ρ) :
    (a.getAt i ρ k).run c s = (k (.var (contents l.toLane p s)[j.toNat])).run c s := by
  simp only [getAt, evm_simp]
  rw [at_run base idx below, get_contents]
  exact load_run base rfl _

theorem setAt_run (base : a.base.eval c = .ok p) (idx : i.eval c = .ok j)
    (arg : e.eval c = .ok x) (below : j.toNat < (contents l.toLane p s).length)
    (k : Unit → Stmt Ty.denote ι ρ) :
    ∃ s', (a.setAt i e ρ k).run c s = (k ()).run c s' ∧
      contents l.toLane p s' = (contents l.toLane p s).set j.toNat x ∧ State.Kept p s s' := by
  refine ⟨_, ?_, contents_write l p s j.isLt x, kept _ _ _ _ _⟩
  simp only [setAt, evm_simp]
  rw [at_run base idx below]
  exact set_run base rfl arg _

theorem grow_run (base : a.base.eval c = .ok p)
    (room : (s.get p.count).toNat + 1 < 2 ^ 256) (k : Element Ty.denote l → Stmt Ty.denote ι ρ) :
    (a.grow ρ k).run c s =
      (k (a.item (.var (s.get p.count)))).run c (s.set p.count (s.get p.count + 1)) := by
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
  have one : (1#256).toNat = 1 := rfl
  simp only [State.get, Place.count] at room ⊢
  simp only [grow, length, Ref.length, evm_simp, resolved, one, room, ite_true]
  rfl

theorem grow_full (base : a.base.eval c = .ok p) (full : (s.get p.count).toNat + 1 = 2 ^ 256)
    (k : Element Ty.denote l → Stmt Ty.denote ι ρ) :
    (a.grow ρ k).run c s = .error (.panic 0x11) := by
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
  have one : (1#256).toNat = 1 := rfl
  simp only [State.get, Place.count] at full
  simp only [grow, length, Ref.length, evm_simp, resolved, one, full, Nat.lt_irrefl, ite_false]

theorem push_run (base : a.base.eval c = .ok p) (arg : e.eval c = .ok x)
    (room : (contents l.toLane p s).length + 1 < 2 ^ 256) (k : Unit → Stmt Ty.denote ι ρ) :
    ∃ s', (a.push e ρ k).run c s = (k ()).run c s' ∧
      contents l.toLane p s' = contents l.toLane p s ++ [x] ∧ State.Kept p s s' := by
  rw [length_contents] at room
  let n := s.get p.count
  let grown := s.set p.count (n + 1)
  refine ⟨write l p grown n.toNat x, ?_, ?_, ?_⟩
  · simp only [push, evm_simp]
    rw [grow_run base room]
    exact set_run base rfl arg _
  · have size : (grown.get p.count).toNat = n.toNat + 1 := by
      have h : grown.get p.count = n + 1 := State.read_write_same _ _ _ _ _ _ trivial
      rw [h, BitVec.toNat_add_of_lt room]
      rfl
    rw [contents_write _ _ _ n.isLt]
    simp only [contents, size, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    have same : value l.toLane p grown = value l.toLane p s := funext (value_count l p s _)
    rw [same]
    simp [n]
  · exact (State.kept_write p s (List.prefix_refl _) .u256 _).trans (kept _ _ _ _ _)

theorem fold_run (base : a.base.eval c = .ok p) {init : Expr Ty.denote σ} {v : σ.denote}
    (hinit : init.eval c = .ok v)
    {body : Element Ty.denote l → Expr Ty.denote σ → Code Ty.denote ι (Expr Ty.denote σ)}
    (f : σ.denote → Nat → σ.denote)
    (step : ∀ (i : Nat) (acc : σ.denote), i < (s.get p.count).toNat →
      (body (a.item (.var (BitVec.ofNat 256 i))) (.var acc)).toStmt.run c s = .ok (f acc i, s))
    (k : Expr Ty.denote σ → Stmt Ty.denote ι ρ) :
    (a.fold init body ρ k).run c s =
      (k (.var ((List.range (s.get p.count).toNat).foldl f v))).run c s := by
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
  simp only [State.get, Place.count] at step ⊢
  simp only [fold, length, Ref.length, evm_simp, resolved, hinit]
  rw [iterate_fold step _ 0 v (by omega)]
  simp only [Except.ok_bind, List.range_eq_range']

theorem toArray_run (base : a.base.eval c = .ok p) (k : Expr Ty.denote (.array t) → Stmt Ty.denote ι ρ) :
    (a.toArray ρ k).run c s = (k (.var (contents l.toLane p s))).run c s := by
  rw [toArray, fold_run base rfl (fun acc i => acc ++ [value l.toLane p s i])]
  · rw [foldl_snoc, List.nil_append]
    rfl
  · intro i acc small
    simp only [evm_simp, Expr.push]
    rw [load_run base (j := BitVec.ofNat 256 i) rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans small (BitVec.isLt _))]
    rfl


theorem length_run (base : a.base.eval c = .ok p) (k : Expr Ty.denote .u256 → Stmt Ty.denote ι ρ) :
    (a.length ρ k).run c s = (k (.var (BitVec.ofNat 256 (contents l.toLane p s).length))).run c s := by
  rw [length, Std.List.length_run base, length_contents]
  simp only [Std.List.contents, List.length_map, List.length_range]

theorem getAt_outOfRange (base : a.base.eval c = .ok p) (idx : i.eval c = .ok j)
    (above : (contents l.toLane p s).length ≤ j.toNat) (k : Expr Ty.denote t → Stmt Ty.denote ι ρ) :
    (a.getAt i ρ k).run c s = .error (.panic 0x32) := by
  simp only [getAt, evm_simp]
  exact at_outOfRange base idx above _

theorem setAt_outOfRange (base : a.base.eval c = .ok p) (idx : i.eval c = .ok j)
    (above : (contents l.toLane p s).length ≤ j.toNat) (k : Unit → Stmt Ty.denote ι ρ) :
    (a.setAt i e ρ k).run c s = .error (.panic 0x32) := by
  simp only [setAt, evm_simp]
  exact at_outOfRange base idx above _

theorem push_full (base : a.base.eval c = .ok p) (full : (contents l.toLane p s).length + 1 = 2 ^ 256)
    (k : Unit → Stmt Ty.denote ι ρ) :
    (a.push e ρ k).run c s = .error (.panic 0x11) := by
  rw [length_contents] at full
  simp only [push, evm_simp]
  exact grow_full base full _

theorem shrink_run (base : a.base.eval c = .ok p) (nonempty : s.get p.count ≠ 0)
    (k : Unit → Stmt Ty.denote ι ρ) :
    (a.shrink ρ k).run c s = (k ()).run c (s.set p.count (s.get p.count - 1)) :=
  Std.List.shrink_run base nonempty _

theorem shrink_empty (base : a.base.eval c = .ok p) (empty : s.get p.count = 0)
    (k : Unit → Stmt Ty.denote ι ρ) : (a.shrink ρ k).run c s = .error (.panic 0x31) :=
  Std.List.shrink_empty base empty _

theorem pop_empty (base : a.base.eval c = .ok p) (empty : contents l.toLane p s = [])
    (k : Expr Ty.denote t → Stmt Ty.denote ι ρ) :
    (a.pop ρ k).run c s = .error (.panic 0x31) := by
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
  have zero : s.read a.base.region a.base.name path .u256 = 0#256 := by
    have size := length_contents l.toLane ⟨a.base.region, a.base.name, path⟩ s
    rw [empty, List.length_nil] at size
    exact BitVec.eq_of_toNat_eq size.symm
  simp only [pop, length, Ref.length, evm_simp, resolved, zero]
  rfl

def eraseLast (l : Lane.Total t) (p : Base) (s : State) : State :=
  let last := s.get p.count - 1
  (write l p s last.toNat t.zero).set p.count last

theorem contents_eraseLast (positive : 0 < (s.get p.count).toNat) :
    contents l.toLane p (eraseLast l p s) = (contents l.toLane p s).dropLast := by
  have pred : (s.get p.count - 1).toNat = (s.get p.count).toNat - 1 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr positive)
  have count : (eraseLast l p s).get p.count = s.get p.count - 1 :=
    State.read_write_same _ _ _ _ _ _ trivial
  apply List.ext_getElem
  · rw [List.length_dropLast, length_contents, length_contents, count, pred]
  · intro i left right
    rw [length_contents, count, pred] at left
    have small := Nat.lt_trans (Nat.lt_of_lt_of_le left (Nat.sub_le _ _)) (s.get p.count).isLt
    rw [List.getElem_dropLast, get_contents, get_contents]
    unfold eraseLast
    rw [value_count, value_write _ _ _ (BitVec.isLt _) small, pred, ite_eq_right (Nat.ne_of_gt left)]

/-- The removed lane is cleared, even when its word is still shared. -/
theorem pop_run (base : a.base.eval c = .ok p) (nonempty : contents l.toLane p s ≠ [])
    (k : Expr Ty.denote t → Stmt Ty.denote ι ρ) :
    (a.pop ρ k).run c s =
      (k (.var ((contents l.toLane p s).getLast nonempty))).run c (eraseLast l p s) ∧
    contents l.toLane p (eraseLast l p s) = (contents l.toLane p s).dropLast ∧
    value l.toLane p (eraseLast l p s) ((contents l.toLane p s).length - 1) = t.zero ∧
    State.Kept p s (eraseLast l p s) := by
  have positive : 0 < (s.get p.count).toNat := by
    rw [← length_contents l.toLane]
    exact List.length_pos_iff.mpr nonempty
  have pred : (s.get p.count - 1).toNat = (s.get p.count).toNat - 1 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr positive)
  refine ⟨?_, contents_eraseLast positive, ?_, (kept l p s _ _).trans
    (State.kept_write _ _ (List.prefix_refl _) _ _)⟩
  · rw [List.getLast_eq_getElem, get_contents, length_contents, ← pred]
    obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok base
    have nz : s.read a.base.region a.base.name path .u256 ≠ 0#256 := by
      simp only [State.get, Place.count] at positive
      intro zero
      simp [zero] at positive
    have one : (1#256).toNat = 1 := rfl
    simp only [State.get, Place.count] at positive
    simp only [pop, length, Ref.length, evm_simp, resolved, nz, decide_false, Bool.not_false,
      ite_true, one, Nat.succ_le_of_lt positive]
    rw [load_run base rfl, set_run base rfl rfl]
    simp only [evm_simp, resolved]
    rfl
  · rw [length_contents, ← pred]
    unfold eraseLast
    rw [value_count, value_write _ _ _ (BitVec.isLt _) (BitVec.isLt _), ite_eq_left rfl]

/-- The same update, observed through the Lean element decoder. -/
theorem list_write {α : Type} (decode : t.denote → α) (index : U256) (v : t.denote) :
    letI := (Entries.packed l decode).list
    (write l p s index.toNat v).as (List α) p =
      (s.as (List α) p).set index.toNat (decode v) := by
  rw [list_view, list_view, contents_write _ _ _ index.isLt, List.map_set]

theorem array_write {α : Type} (decode : t.denote → α) (index : U256) (v : t.denote) :
    letI := (Entries.packed l decode).array
    (write l p s index.toNat v).as (Array α) p =
      (s.as (Array α) p).setIfInBounds index.toNat (decode v) := by
  apply Array.toList_inj.mp
  rw [array_view, array_view, contents_write _ _ _ index.isLt, List.map_set,
    Array.toList_setIfInBounds, List.toList_toArray, List.toList_toArray]

end Omegyu.Std.Packing.Sequence

namespace Omegyu.Listing

variable {σ : Shape} {S : (Ty → Type) → Type}
  {l : Listing σ S Ty.denote} {p : Place (.list σ)} {s : State} {c : Context} {ι : Operand}
  {ρ : Ty}

theorem direct_item {α : Type} [Storable α σ S] {V : Ty → Type}
    (r : Ref V (.list σ)) (i : Expr V .u256) :
    letI := (Std.Packing.Entries.direct α).list
    (Storable.store (List α) r).item i = Storable.store α (r.item i) := rfl

/-- At an outer level the continuation receives the element's own
storage handle, including its layout for the next index. -/
theorem at_run (base : l.toRef.eval c = .ok p) {i : Expr Ty.denote .u256} {j : U256}
    (idx : i.eval c = .ok j) (below : j < s.get p.count) (k : S Ty.denote → Stmt Ty.denote ι ρ) :
    (l.at i ρ k).run c s =
      (k (l.item (.var j))).run c s := by
  simp only [Listing.at, evm_simp]
  rw [Std.List.at_run base idx below]
  rfl

theorem grow_run (base : l.toRef.eval c = .ok p)
    (room : (s.get p.count).toNat + 1 < 2 ^ 256) (k : S Ty.denote → Stmt Ty.denote ι ρ) :
    (l.grow ρ k).run c s =
      (k (l.item (.var (s.get p.count)))).run c
        (s.set p.count (s.get p.count + 1)) := by
  simp only [grow, evm_simp]
  rw [Std.List.grow_run base room]
  rfl

theorem fold_run (base : l.toRef.eval c = .ok p) {τ : Ty} {init : Expr Ty.denote τ} {v : τ.denote}
    (hinit : init.eval c = .ok v)
    {body : S Ty.denote → Expr Ty.denote τ → Code Ty.denote ι (Expr Ty.denote τ)}
    (f : τ.denote → Nat → τ.denote)
    (step : ∀ (i : Nat) (acc : τ.denote), i < (s.get p.count).toNat →
      (body (l.item (.var (BitVec.ofNat 256 i))) (.var acc)).toStmt.run c s = .ok (f acc i, s))
    (k : Expr Ty.denote τ → Stmt Ty.denote ι ρ) :
    (l.fold init body ρ k).run c s =
      (k (.var ((List.range (s.get p.count).toNat).foldl f v))).run c s :=
  Std.List.fold_run base hinit (body := fun r => body (l.child r)) f step k

end Omegyu.Listing
