import Omegyu.Std.Storage.Packing.Reservation

/-!
# Least space around fixed reservations

Compare against any ordered placement of the same automatic fields.
A competitor may leave holes and choose different legal positions inside
a field. Reservations are held fixed. Their validity relative to each
other is a separate check when the record is assembled.
-/

namespace Omegyu.Std.Packing.Reservation

variable {α : Type} {s : Space} {p q : Nat} {rs : List Interval} {a : Interval}

/-- Each field starts at a legal bit and admits a layout entirely on
one side of each reservation. -/
def Space.Legal (s : Space) (p : Nat) (rs : List Interval) (a : Interval) : Prop :=
  p ≤ a.start ∧ a.start % 256 + s.first.val ≤ 256 ∧ s.Fits a.start a.stop ∧
    ∀ x ∈ rs, a.stop ≤ x.start ∨ x.stop ≤ a.start

private theorem Space.place_legal (s : Space) (p : Nat) (rs : List Interval)
    (room : ∀ x ∈ rs, (s.place p).stop ≤ x.start) : s.Legal p rs (s.place p) :=
  ⟨Range.le_start p _, Range.fits p _, (s.tight _ _).mpr (Nat.le_refl _),
    fun x h => .inl (room x h)⟩

theorem Space.available_legal (s : Space) (p : Nat)
    (sorted : rs.Pairwise fun x y => x.start ≤ y.start) :
    s.Legal p rs (s.available p rs) := by
  induction rs generalizing p with
  | nil => exact s.place_legal p [] (by simp)
  | cons x xs ih =>
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp sorted
    rw [available]
    split
    · next room =>
      apply s.place_legal
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact room
      · exact Nat.le_trans room (before _ h)
    · obtain ⟨after, inside, fits, clear⟩ := ih (max p x.stop) rest
      refine ⟨Nat.le_trans (Nat.le_max_left ..) after, inside, fits, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact .inr (Nat.le_trans (Nat.le_max_right ..) after)
      · exact clear _ h

/-- Both endpoints dominate those chosen by the allocator. -/
theorem Space.earliest (h : s.Legal p rs a) :
    (s.available p rs).start ≤ a.start ∧ (s.available p rs).stop ≤ a.stop := by
  induction rs generalizing p with
  | nil =>
    have first := Range.earliest (n := s.first) h.1 h.2.1
    exact ⟨first, Nat.le_trans (s.monotone first) ((s.tight _ _).mp h.2.2.1)⟩
  | cons x xs ih =>
    have first : (s.place p).start ≤ a.start := Range.earliest (n := s.first) h.1 h.2.1
    have last : (s.place p).stop ≤ a.stop :=
      Nat.le_trans (s.monotone first) ((s.tight _ _).mp h.2.2.1)
    rw [available]
    split
    · exact ⟨first, last⟩
    · next noRoom =>
      obtain ⟨after, inside, fits, clear⟩ := h
      have right := (clear x List.mem_cons_self).resolve_left fun left =>
        noRoom (Nat.le_trans last left)
      exact ih ⟨Nat.max_le.mpr ⟨after, right⟩, inside, fits,
        fun y hy => clear y (List.mem_cons_of_mem _ hy)⟩

/-- The placement must preserve the fields themselves and their order. -/
inductive Schedule (space : α → Space) (rs : List Interval) :
    Nat → List α → List (α × Interval) → Prop
  | nil {p : Nat} : Schedule space rs p [] []
  | cons {p : Nat} {f : α} {fs : List α} {a : Interval} {ys : List (α × Interval)}
      (head : (space f).Legal p rs a)
      (tail : Schedule space rs a.stop fs ys) :
      Schedule space rs p (f :: fs) ((f, a) :: ys)

variable {space : α → Space} {fs : List α} {ys : List (α × Interval)}

/-- No two automatic members share a bit, even when an interval spans
multiple words. The argument applies to any legal schedule. -/
theorem Schedule.separated (h : Schedule space rs p fs ys) :
    (∀ y ∈ ys, p ≤ y.2.start) ∧ ys.Pairwise (fun x y => x.2.stop ≤ y.2.start) := by
  induction h with
  | nil => simp
  | @cons _ f _ a _ head _ ih =>
    have step : a.start ≤ a.stop :=
      Nat.le_trans ((space f).advance _) (((space f).tight _ _).mp head.2.2.1)
    refine ⟨?_, List.pairwise_cons.mpr ih⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | later
    · exact head.1
    · exact Nat.le_trans head.1 (Nat.le_trans step (ih.1 y later))

private theorem sorted (rs : List Interval) :
    (ordered rs).Pairwise fun x y => x.start ≤ y.start := by
  have h := List.pairwise_mergeSort (le := fun (x y : Interval) => decide (x.start ≤ y.start))
    (by simp only [decide_eq_true_eq]; intros; omega)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; intros; omega) rs
  exact h.imp fun e => of_decide_eq_true e

private theorem legal (space : α → Space) (rs : List Interval) (fs : List α) (p : Nat) :
    Schedule space rs p fs (assign space (ordered rs) p fs) := by
  induction fs generalizing p with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨after, inside, fits, clear⟩ := (space f).available_legal p (sorted rs)
    exact .cons ⟨after, inside, fits, fun x hx => clear x (List.mem_mergeSort.mpr hx)⟩ (ih _)

theorem plan_legal (space : α → Space) (rs : List Interval) (fs : List α) :
    Schedule space rs 0 fs (plan space rs fs) :=
  legal space rs fs 0

def finish (p : Nat) (xs : List (α × Interval)) : Nat :=
  xs.foldl (fun _ x => x.2.stop) p

private theorem Schedule.least (h : Schedule space rs p fs ys) (before : q ≤ p) :
    finish q (assign space (ordered rs) q fs) ≤ finish p ys := by
  induction h generalizing q with
  | nil => exact before
  | @cons _ f _ a _ head _ ih =>
    obtain ⟨after, inside, fits, clear⟩ := head
    have step := Space.earliest (rs := ordered rs) (p := q)
      (s := space f) (a := a) ⟨Nat.le_trans before after, inside, fits,
        fun x hx => clear x (List.mem_mergeSort.mp hx)⟩
    exact ih step.2

/-- The budget accounts for both the fixed and the automatic fields. -/
def words (rs : List Interval) (xs : List (α × Interval)) : Nat :=
  slots (max ((rs.map Interval.stop).max?.getD 0) (finish 0 xs))

theorem plan_minimal (h : Schedule space rs 0 fs ys) :
    words rs (plan space rs fs) ≤ words rs ys := by
  have le := h.least (Nat.le_refl _)
  unfold plan words slots
  omega

end Omegyu.Std.Packing.Reservation
