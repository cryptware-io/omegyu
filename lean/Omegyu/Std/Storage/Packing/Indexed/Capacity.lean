import Omegyu.Std.Storage.Packing.Measured
import Omegyu.Std.Storage.Packing.Lane.Law

/-!
# Slot budgets for indexed storage

Each data word can contain several complete elements with arbitrary
padding. A separate element owns an integral number of words and its
side components. This covers zero-sized elements, nested values and
recursive node formats. The sequence length has its own fixed slot.
-/

namespace Omegyu.Std.Packing

namespace Request

variable {r : Request} {p e q f : Nat} {stop : Nat → Nat}

/-- A placement can be translated to any interval at least as wide
inside one word. Translation preserves the order and the tag choices. -/
theorem Fits.move (h : r.Fits p e) (room : q + e ≤ p + f) (last : f ≤ 256) :
    r.Fits q f := by
  induction r generalizing p e q f with
  | empty =>
    have := h.advance
    exact (show q ≤ f by omega)
  | scalar w =>
    obtain ⟨start, lo, _, hi⟩ := h
    exact ⟨q, Nat.le_refl _, by have := Nat.mod_le q 256; omega, by omega⟩
  | tag =>
    obtain ⟨w, enough, start, lo, _, hi⟩ := h
    exact ⟨w, enough, q, Nat.le_refl _, by have := Nat.mod_le q 256; omega, by omega⟩
  | seq _ _ left right =>
    obtain ⟨mid, a, b⟩ := h
    have := a.advance
    have := b.advance
    exact ⟨q + (mid - p), left a (by omega) (by omega), right b (by omega) last⟩
  | overlay _ _ left right => exact ⟨left h.1 room last, right h.2 room last⟩

theorem Tight.in_word (h : r.Tight stop) (last : e ≤ 256) :
    r.Fits p e ↔ p + stop 0 ≤ e := by
  constructor
  · intro fits
    have := fits.advance
    have small := (h 0 (e - p)).mp (fits.move (by omega) (by omega))
    omega
  · intro fits
    exact ((h 0 _).mpr (Nat.le_refl _)).move (by omega) last

/-- The elements can use different widths and gaps, and each occurrence
of a sum is free to choose its own valid tag width. -/
theorem Tight.repeat_in_word (h : r.Tight stop) (n : Nat) (last : e ≤ 256) :
    (sequence (List.replicate n r)).Fits p e ↔ p + n * stop 0 ≤ e := by
  induction n generalizing p with
  | zero => simp [sequence, Fits]
  | succ n ih =>
    rw [List.replicate_succ, sequence, Fits, Nat.succ_mul]
    constructor
    · rintro ⟨mid, first, rest⟩
      have := (h.in_word (Nat.le_trans rest.advance last)).mp first
      have := (ih (p := mid)).mp rest
      omega
    · intro room
      exact ⟨p + stop 0, (h.in_word (by omega)).mpr (Nat.le_refl _), ih.mpr (by omega)⟩

/-- A legal placement of a given number of elements in a slot budget.
The grouping, padding and cuts between elements may
vary from one word to the next. -/
inductive Batch (r : Request) (side : Ty) : Nat → Nat → Prop where
  | done (spare : Nat) : Batch r side 0 spare
  | separate {n k w} (space : ∃ q, q + side.size ≤ w ∧ r.Fits 0 (q * 256))
      (rest : Batch r side n k) : Batch r side (1 + n) (w + k)
  | share {n k m} (inline : Image.empty side = true)
      (group : (sequence (List.replicate m r)).Fits 0 256)
      (rest : Batch r side n k) : Batch r side (m + n) (1 + k)

namespace Batch

variable {side : Ty} {n k : Nat}

/-- Charge the budget for a group and continue on the remaining
elements. The same induction handles lanes and whole images. -/
theorem bound (placed : Batch r side n k) (size capacity : Nat)
    (single : ∀ w, (∃ q, q + side.size ≤ w ∧ r.Fits 0 (q * 256)) → size ≤ w * capacity)
    (many : ∀ m, Image.empty side = true →
      (sequence (List.replicate m r)).Fits 0 256 → m * size ≤ capacity) :
    n * size ≤ k * capacity := by
  induction placed with
  | done => simp
  | separate space _ ih =>
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (single _ space) ih
  | share inline group _ ih =>
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (many _ inline group) ih

theorem shared_iff (tight : r.Tight stop) (positive : 0 < stop 0)
    (inline : Image.empty side = true) {capacity : Nat}
    (width : ∀ m, m ≤ capacity ↔ m * stop 0 ≤ 256) (pos : 0 < capacity) :
    Batch r side n k ↔ n ≤ k * capacity := by
  have fits (m : Nat) : (sequence (List.replicate m r)).Fits 0 256 ↔ m ≤ capacity := by
    rw [tight.repeat_in_word m (Nat.le_refl _), Nat.zero_add, width]
  constructor
  · intro placed
    rw [← Nat.mul_one n]
    apply placed.bound
    · rintro w ⟨q, le, room⟩
      have := (tight _ _).mp room
      exact Nat.mul_pos (by omega) pos
    · intro m _ group
      rw [Nat.mul_one]
      exact (fits m).mp group
  · intro room
    induction k generalizing n with
    | zero =>
      simp at room
      subst n
      exact done 0
    | succ k ih =>
      rw [Nat.succ_mul] at room
      have rest := ih (n := n - capacity) (by omega)
      have placed := share inline ((fits _).mpr (Nat.min_le_right n capacity)) rest
      rwa [show min n capacity + (n - capacity) = n by omega, Nat.add_comm 1] at placed

theorem whole_iff (tight : r.Tight stop)
    (whole : ¬ (0 < stop 0 ∧ stop 0 ≤ 128 ∧ Image.empty side = true)) {size : Nat}
    (budget : ∀ w, size ≤ w ↔ ∃ q, q + side.size ≤ w ∧ r.Fits 0 (q * 256)) :
    Batch r side n k ↔ n * size ≤ k := by
  constructor
  · intro placed
    rw [← Nat.mul_one k]
    apply placed.bound
    · intro w fits
      simpa using (budget w).mpr fits
    · intro m inline group
      have sideSize := (Image.empty_unique side inline).1
      have room := (tight.repeat_in_word m (Nat.le_refl _)).mp group
      by_cases pos : 0 < stop 0
      · have large : 128 < stop 0 := Nat.lt_of_not_ge fun le => whole ⟨pos, le, inline⟩
        have small : m ≤ 1 := by
          apply Nat.le_of_not_gt
          intro bad
          have := Nat.mul_le_mul_right (stop 0) (show 2 ≤ m by omega)
          omega
        cases m with
        | zero => simp
        | succ m =>
          obtain rfl : m = 0 := by omega
          rw [Nat.one_mul]
          exact (budget 1).mpr ⟨1, by omega, (tight _ _).mpr (by omega)⟩
      · have zero := (budget 0).mpr ⟨0, by omega, (tight _ _).mpr (by omega)⟩
        simp [Nat.eq_zero_of_le_zero zero]
  · intro room
    induction n generalizing k with
    | zero => exact done k
    | succ n ih =>
      rw [Nat.succ_mul] at room
      have rest := ih (k := k - size) (by omega)
      have placed := separate ((budget size).mp (Nat.le_refl _)) rest
      rwa [Nat.add_sub_of_le (show size ≤ k by omega), Nat.add_comm 1] at placed

end Batch
end Request

namespace Indexed

variable {t : Ty}

/-- Data words through the last indexed block. The count root is separate. -/
def dataWords (f : Indexed t) : Nat → Nat
  | 0 => 0
  | n + 1 => (n / f.perWord + 1) * f.storage.span

/-- A budget covers precisely the complete images reached by the
quotient used for addressing each logical element. -/
theorem dataWords_le_iff (f : Indexed t) (n k : Nat) :
    f.dataWords n ≤ k ↔ ∀ i < n, (i / f.perWord + 1) * f.storage.span ≤ k := by
  cases n with
  | zero => simp [dataWords]
  | succ n =>
    constructor
    · intro h i less
      have le := Nat.div_le_div_right (Nat.le_of_lt_succ less) (c := f.perWord)
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ le)) h
    · intro h
      exact h n (Nat.lt_succ_self n)

theorem shared_words (l : Lane t) (n k : Nat) :
    (shared l).dataWords n ≤ k ↔ n ≤ k * l.perWord := by
  cases n with
  | zero => simp [dataWords]
  | succ n =>
    change (n / l.perWord + 1) * 1 ≤ k ↔ _
    rw [Nat.mul_one]
    exact Nat.div_lt_iff_lt_mul l.count_pos

theorem whole_words (a : Access t) (n : Nat) :
    (whole a).dataWords n = n * a.storage.span := by
  cases n <;> simp [dataWords, perWord, storage]

variable {c : Context}

theorem item_eval {σ : Shape} {ys : Ref Ty.denote (.list σ)} {q : Place (.list σ)}
    {j : U256} {i : Expr Ty.denote .u256}
    (place : ys.eval c = .ok q) (idx : i.eval c = .ok j) :
    (ys.item i).eval c = .ok (q.item j) := by
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok place
  simp [Ref.eval, evm_simp, resolved, idx, Place.item]

variable (f : Indexed t) {xs : Ref Ty.denote (.list f.storage)} {p : Place (.list f.storage)}

theorem block_eval (base : xs.eval c = .ok p) {i : Expr Ty.denote .u256} {j : U256}
    (idx : i.eval c = .ok j) :
    (f.block xs i).eval c = .ok (p.item (BitVec.ofNat 256 (j.toNat / f.perWord))) := by
  cases f with
  | shared l => exact item_eval base (l.index_eval idx)
  | whole r =>
    simp only [perWord, Nat.div_one, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact item_eval base idx

/-- Every successfully evaluated index below the length selects an
entire block within the budget, and every required block is reachable. -/
theorem blocks_le_iff (base : xs.eval c = .ok p) (n : U256) (k : Nat) :
    f.dataWords n.toNat ≤ k ↔
      ∀ (i : Expr Ty.denote .u256) (j : U256), i.eval c = .ok j → j.toNat < n.toNat →
        ∃ w : U256, (f.block xs i).eval c = .ok (p.item w) ∧
          (w.toNat + 1) * f.storage.span ≤ k := by
  rw [dataWords_le_iff]
  constructor
  · intro room i j idx below
    refine ⟨_, f.block_eval base idx, ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) j.isLt)]
    exact room _ below
  · intro covers i below
    have small := Nat.lt_trans below n.isLt
    let j := BitVec.ofNat 256 i
    have eq : j.toNat = i := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt small)
    obtain ⟨w, loc, room⟩ := covers (.var j) j rfl (by rwa [eq])
    rw [f.block_eval base (j := j) rfl, eq] at loc
    have same := congrArg Place.path (Except.ok.inj loc)
    have path := List.append_cancel_left (as := p.path) same
    simp only [List.cons.injEq, Step.item.injEq, and_true] at path
    rwa [← path, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small)] at room

end Indexed

namespace Lane

variable {t : Ty} {r : Request} {f : Format t}

/-- A packed list of values and a list of writable records use the
same minimum number of data words for a tight element format. -/
theorem of_capacity (h : Shareable f) (tight : r.Tight f.stop) (n k : Nat) :
    (Indexed.shared (of f h)).dataWords n ≤ k ↔ r.Batch f.side n k := by
  rw [Indexed.shared_words]
  exact (Request.Batch.shared_iff tight h.1 h.2.2 (of f h).capacity (of f h).count_pos).symm

end Lane

/-- Dynamic conversion preserves the number of heads in each image. -/
theorem Measured.separate_words {t : Ty} (m : Measured t)
    (separate : ¬ Lane.Shareable m.toFormat) (n : Nat) :
    m.indexed.dataWords n = n * m.storage.size := by
  rw [indexed, dite_eq_right separate, Indexed.whole_words, representation, Change.finish_size]

/-- The actual choice of element representation fits exactly those
budgets admitting a legal batch, for every measured format. -/
theorem Measured.indexed_words {t : Ty} (m : Measured t) (n k : Nat) :
    m.indexed.dataWords n ≤ k ↔ m.request.Batch m.side n k := by
  unfold indexed
  split
  · next h => exact Lane.of_capacity h m.tight n k
  · next h =>
    rw [Indexed.whole_words]
    exact (Request.Batch.whole_iff m.tight h m.storage_le_iff).symm

/-- At a resolved base in either storage region, a legal placement
exists exactly when every in-bounds reference fits the budget. -/
theorem Measured.indexed_capacity {t : Ty} (m : Measured t) {c : Context}
    {xs : Ref Ty.denote (.list m.indexed.storage)} {p : Place (.list m.indexed.storage)}
    (base : xs.eval c = .ok p) (n : U256) (k : Nat) :
    m.request.Batch m.side n.toNat k ↔
      ∀ (i : Expr Ty.denote .u256) (j : U256), i.eval c = .ok j → j.toNat < n.toNat →
        ∃ w : U256, (m.indexed.block xs i).eval c = .ok (p.item w) ∧
          (w.toNat + 1) * m.indexed.storage.span ≤ k := by
  rw [← m.indexed_words, m.indexed.blocks_le_iff base]

end Omegyu.Std.Packing
