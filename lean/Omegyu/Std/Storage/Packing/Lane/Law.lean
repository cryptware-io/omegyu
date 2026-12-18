import Omegyu.Std.Storage.Packing.Lane
import Omegyu.Std.Storage.Packing.Projection.Law

/-!
# Indexed packing within one word

The quotient chooses a word and the remainder chooses one of its
elements. The computed shift fits the EVM word. Writing a value keeps
every bit outside the element, including padding at the top of the word.

Mutations rejected in isolation on 2026-12-15

* A 255-bit budget breaks `capacity`. Adding one to the shift breaks `inside`.
* Retaining the selected bits breaks `bit_put`. Shifting the read by
  one extra bit breaks `read_put`.
* Swapping division and remainder independently breaks `index_eval`
  and `shift_eval`. A left shift on load breaks `extract_eval`. Using
  OR to clear the destination breaks `replace_eval`.
-/

namespace Omegyu.Std.Packing.Lane

variable {t : Ty} (l : Lane t)

theorem count_pos : 0 < l.perWord := Nat.div_pos l.fits l.positive

theorem capacity (n : Nat) : n ≤ l.perWord ↔ n * l.width ≤ 256 :=
  Nat.le_div_iff_mul_le l.positive

theorem inside (i : Nat) : l.offset i + l.width ≤ 256 := by
  have h := (l.capacity _).mp (Nat.mod_lt i l.count_pos)
  rwa [Nat.succ_mul] at h

theorem offset_lt (i : Nat) : l.offset i < 256 := by
  have := l.inside i
  have := l.positive
  omega

theorem apart {i j : Nat} (other : i % l.perWord ≠ j % l.perWord) :
    l.offset i + l.width ≤ l.offset j ∨ l.offset j + l.width ≤ l.offset i := by
  unfold offset
  rcases Nat.lt_or_gt_of_ne other with lt | gt
  · exact .inl (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt)
  · exact .inr (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ gt)

/-- Encoding into a cleared word never sets any of the higher bits. -/
theorem encode_high (x : t.denote) {i : Nat} (hi : l.width ≤ i) :
    (l.encode x).getLsbD i = false := by
  by_cases h : i < 256
  · have outside := l.format.frame 0 x (Block.single.words (0 : U256)) i (.inr (Nat.le_trans l.room hi))
    simp only [bit, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h] at outside
    exact outside.trans (by simp [Block.single])
  · exact BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt h)

theorem bit_put (i : Nat) (w : U256) (x : t.denote) {j : Nat} (hj : j < 256) :
    (l.put i w x).getLsbD j =
      if l.offset i ≤ j ∧ j < l.offset i + l.width then (l.encode x).getLsbD (j - l.offset i)
      else w.getLsbD j := by
  simp only [put, mask, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hj,
    show j - l.offset i < 256 by omega, decide_true, Bool.true_and]
  by_cases lo : j < l.offset i
  · simp [lo, Nat.not_le.mpr lo]
  · by_cases high : j < l.offset i + l.width
    · simp [lo, high, Nat.le_of_not_lt lo, show j - l.offset i < l.width by omega]
    · have ge : l.width ≤ j - l.offset i := by omega
      simp [lo, high, Nat.not_lt.mpr ge, l.encode_high x ge]

private theorem agree {w z : U256} (h : ∀ j, j < l.width → w.getLsbD j = z.getLsbD j) :
    l.part.read w = l.part.read z := by
  apply l.format.congr
  intro j _ hi
  have small := Nat.lt_of_lt_of_le hi l.room
  have below := Nat.lt_of_lt_of_le small l.fits
  unfold bit
  rw [Nat.div_eq_of_lt below, Nat.mod_eq_of_lt below]
  exact h j small

theorem read_put (i : Nat) (w : U256) (x : t.denote) (ok : l.format.Fits x) :
    l.read i (l.put i w x) = x := by
  refine Eq.trans (l.agree (z := l.encode x) ?_) (l.part.read_put _ _ ok)
  intro j hj
  have := l.inside i
  rw [BitVec.getLsbD_ushiftRight, l.bit_put _ _ _ (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem read_other {i j : Nat} (other : i % l.perWord ≠ j % l.perWord)
    (w : U256) (x : t.denote) : l.read j (l.put i w x) = l.read j w := by
  apply l.agree
  intro a ha
  have := l.inside j
  have := l.apart other
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, l.bit_put _ _ _ (by omega),
    ite_eq_right (by omega)]

variable {c : Context} {i w : Expr Ty.denote .u256} {j word : U256}

private theorem count_small : l.perWord < 2 ^ 256 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)

private theorem count_ne : BitVec.ofNat 256 l.perWord ≠ 0 := by
  intro h
  have val := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l.count_small] at val
  exact Nat.ne_of_gt l.count_pos val

theorem index_eval (idx : i.eval c = .ok j) :
    (l.index i).eval c = .ok (BitVec.ofNat 256 (j.toNat / l.perWord)) := by
  simp only [index, Expr.eval, idx, pure, Except.pure, Except.ok_bind, BinOp.eval, l.count_ne, ↓reduceIte]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have bound := Nat.lt_of_le_of_lt (Nat.div_le_self j.toNat l.perWord) j.isLt
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l.count_small,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem shift_eval (idx : i.eval c = .ok j) :
    (l.shift i).eval c = .ok (BitVec.ofNat 256 (l.offset j.toNat)) := by
  simp only [shift, Expr.eval, idx, pure, Except.pure, Except.ok_bind, BinOp.eval, l.count_ne, ↓reduceIte]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have width : l.width < 2 ^ 256 := Nat.lt_of_le_of_lt l.fits (by decide)
  rw [BitVec.toNat_mul, BitVec.toNat_umod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt l.count_small, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width, BitVec.toNat_ofNat]
  rfl

private theorem amount (n : Nat) :
    (BitVec.ofNat 256 (l.offset n)).toNat = l.offset n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (l.offset_lt n) (by decide))]

theorem extract_eval (idx : i.eval c = .ok j) (hw : w.eval c = .ok word) :
    (l.extract i w).eval c = .ok (l.read j.toNat word) := by
  have moved : (Expr.bin .shr w (l.shift i)).eval c = .ok (word >>> l.offset j.toNat) := by
    rw [Expr.eval, hw, Except.ok_bind, l.shift_eval idx, Except.ok_bind, BinOp.eval, l.amount]
    rfl
  exact l.part.extract_eval moved

theorem replace_eval {e : Expr Ty.denote t} {x : t.denote}
    (idx : i.eval c = .ok j) (hw : w.eval c = .ok word) (value : e.eval c = .ok x)
    (ok : l.format.Fits x) :
    (l.replace i w e).eval c = .ok (l.put j.toNat word x) := by
  have stored := l.part.replace_eval (c := c) (w := (0 : U256)) (e := .const (0 : U256)) rfl value ok
  change Expr.eval (τ := .u256) (l.part.replace (.const (0 : U256)) e) c = .ok (l.encode x) at stored
  have amount := l.shift_eval idx
  unfold replace
  have bound : l.offset j.toNat < (256 : Fin 257).val := l.offset_lt _
  simp only [Expr.eval, hw, amount, pure, Except.pure, Except.ok_bind, BinOp.eval, UnOp.eval,
    l.amount, bound, l.offset_lt, ↓reduceIte]
  rw [stored, Except.ok_bind, Except.ok_bind]
  rfl

end Omegyu.Std.Packing.Lane
