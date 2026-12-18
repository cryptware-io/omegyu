import Omegyu.Compile.Law.Codec.Text
import Omegyu.Compile.Law.Codec.Canon

/-!
# What the checks of a byte string evaluate to

The expressions `string` computes, for a length `L` read as a word: its
span (`span_eval`), the shift that keeps the bytes after it up to a whole
word (`padding_eval`), and the comparisons it reverts on (`xor_eval`,
`gt_eval`).  `overruns_eval`: an allocation goes on exactly when its end is
below `2 ^ 64`.
-/

namespace Omegyu.Compile.Codec

theorem xor_eval (c : Ir.Context) (ρ : Ir.Vars) (x y : Ir.Expr) :
    (Ir.Expr.bin .xor x y).eval c ρ = 0 ↔ x.eval c ρ = y.eval c ρ :=
  BitVec.xor_eq_zero_iff

theorem gt_eval (c : Ir.Context) (ρ : Ir.Vars) (x y : Ir.Expr) :
    (Ir.Expr.bin .gt x y).eval c ρ = 0 ↔ (x.eval c ρ).toNat ≤ (y.eval c ρ).toNat := by
  show Ir.ofBool (decide (y.eval c ρ < x.eval c ρ)) = 0 ↔ _
  rw [ofBool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def]
  omega

theorem and_not31 (n : Nat) (lt : n < 2 ^ 256) : n &&& (2 ^ 256 - 1 - 31) = n / 32 * 32 := by
  have mask : 2 ^ 256 - 1 - 31 = (2 ^ 251 - 1) <<< 5 := by decide
  have whole : n / 32 * 32 = (n / 32 % 2 ^ 251) <<< 5 := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [mask, whole]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_two_pow_sub_one, ge_iff_le]
  by_cases h : 5 ≤ i
  · rw [show n / 32 = n >>> 5 by rw [Nat.shiftRight_eq_div_pow], Nat.testBit_shiftRight,
      show 5 + (i - 5) = i by omega]
    simp only [h, decide_true, Bool.true_and, Bool.and_comm]
  · simp [h]

/-- The combined lengths of two byte strings round up without wrapping,
even before checking whether the combined buffer will fit. -/
theorem ceil32_eval (c : Ir.Context) (ρ : Ir.Vars) (e : Ir.Expr) (L : Nat)
    (at_ : e.eval c ρ = BitVec.ofNat 256 L) (fits : L + 31 < 2 ^ 256) :
    (ceil32 e).eval c ρ = BitVec.ofNat 256 (32 * chunks L) := by
  unfold ceil32
  split
  · next w =>
    simp only [Ir.Expr.eval] at at_
    subst at_
    simp only [eval_lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L < 2 ^ 256 by omega)]
    congr 1; unfold chunks; omega
  · apply BitVec.eq_of_toNat_eq
    show ((e.eval c ρ + BitVec.ofNat 256 31) &&& ~~~BitVec.ofNat 256 31).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_add, at_]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show L < 2 ^ 256 by omega), Nat.mod_eq_of_lt (by decide : 31 < 2 ^ 256),
      Nat.mod_eq_of_lt (show L + 31 < 2 ^ 256 by omega), and_not31 _ (by omega),
      Nat.mod_eq_of_lt (by unfold chunks; omega)]
    unfold chunks; omega

/-- The bytes a byte string of `L` bytes takes, length word included. -/
theorem span_eval (c : Ir.Context) (ρ : Ir.Vars) (e : Ir.Expr) (L : Nat)
    (at_ : e.eval c ρ = BitVec.ofNat 256 L) (fits : L + 31 < 2 ^ 256) :
    (span e).eval c ρ = BitVec.ofNat 256 (32 * chunks L + 32) := by
  rw [span, eval_plus, ceil32_eval c ρ e L at_ fits, ← BitVec.ofNat_add]

/-- The code's shift of the word after a byte string of `L` bytes keeps the
bytes after it up to a whole word. -/
theorem padding_eval (c : Ir.Context) (ρ : Ir.Vars) (e x : Ir.Expr) (L : Nat)
    (at_ : e.eval c ρ = BitVec.ofNat 256 L) (fits : L < 2 ^ 256) :
    (Ir.Expr.bin .shr (.bin .sub (lit 256) (.bin .shl (lit 3)
      (.bin .and (.bin .sub (lit 0) e) (lit 31)))) x).eval c ρ =
        x.eval c ρ >>> (256 - 8 * padOf L) := by
  have pad : (Ir.Expr.bin .and (.bin .sub (lit 0) e) (lit 31)).eval c ρ =
      BitVec.ofNat 256 (padOf L) := by
    apply BitVec.eq_of_toNat_eq
    show ((BitVec.ofNat 256 0 - e.eval c ρ) &&& BitVec.ofNat 256 31).toNat = _
    rw [at_, BitVec.toNat_and, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt fits]
    rw [show (31 : Nat) % 2 ^ 256 = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show padOf L < 2 ^ 256 by unfold padOf; omega)]
    unfold padOf
    by_cases zero : L = 0
    · subst zero; decide
    · rw [Nat.mod_eq_of_lt (show 2 ^ 256 - L < 2 ^ 256 by omega)]
      omega
  have small : padOf L < 32 := by unfold padOf; omega
  show Ir.Op2.eval .shr (Ir.Op2.eval .sub _ (Ir.Op2.eval .shl _ _)) _ = _
  simp only [Ir.Op2.eval, Ir.Expr.eval] at pad ⊢
  rw [pad]
  simp only [eval_lit, BitVec.toNat_ofNat, show 3 % 2 ^ 256 = 3 by decide,
    show (3 : Nat) < 256 by decide, ↓reduceIte]
  congr 1
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show padOf L < 2 ^ 256 by omega),
    Nat.shiftLeft_eq, show (256 : Nat) % 2 ^ 256 = 256 by decide]
  rw [Nat.mod_eq_of_lt (show padOf L * 2 ^ 3 < 2 ^ 256 by omega)]
  omega

theorem shr64_eval (c : Ir.Context) (ρ : Ir.Vars) (p : Ir.Expr) (P : Nat)
    (hp : p.eval c ρ = BitVec.ofNat 256 P) (small : P < 2 ^ 256) :
    (Ir.Expr.bin .shr (lit 64) p).eval c ρ = 0 ↔ P < 2 ^ 64 := by
  show p.eval c ρ >>> (BitVec.ofNat 256 64).toNat = 0 ↔ _
  rw [hp, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, show 64 % 2 ^ 256 = 64 by decide,
    Nat.shiftRight_eq_div_pow]
  rw [show (0 : U256).toNat = 0 from rfl, Nat.div_eq_zero_iff_lt (by decide)]

/-- An allocation of `n` bytes from `P` goes on exactly when they end below
`2 ^ 64`. -/
theorem overruns_eval (c : Ir.Context) (ρ : Ir.Vars) (p size : Ir.Expr) (P n : Nat)
    (hp : p.eval c ρ = BitVec.ofNat 256 P) (hn : size.eval c ρ = BitVec.ofNat 256 n)
    (small : P + n < 2 ^ 256) :
    (overruns p size).eval c ρ = 0 ↔ P + n < 2 ^ 64 := by
  unfold overruns
  split
  · next k =>
    have known : k.toNat = n := by
      simp only [Ir.Expr.eval] at hn
      rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split
    · next zero =>
      rw [shr64_eval c ρ p P hp (by omega)]
      have : n = 0 := by rw [← known, zero]; rfl
      omega
    · split
      · next _ within =>
        rw [gt_eval, hp]
        simp only [eval_lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show P < 2 ^ 256 by omega),
          Nat.mod_eq_of_lt (show heapLimit - k.toNat < 2 ^ 256 by unfold heapLimit; omega)]
        unfold heapLimit at within ⊢
        omega
      · next _ far =>
        unfold heapLimit at far
        simp only [eval_lit, BitVec.ofNat_eq_ofNat]
        constructor
        · intro one; cases one
        · omega
  show (Ir.Op2.eval .or (Ir.Op2.eval .or (p.eval c ρ) (size.eval c ρ))
    (Ir.Op2.eval .add (p.eval c ρ) (size.eval c ρ))) >>> (BitVec.ofNat 256 64).toNat = 0 ↔ _
  simp only [Ir.Op2.eval, hp, hn]
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_or,
    BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show P < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show n < 2 ^ 256 by omega), Nat.mod_eq_of_lt small,
    show 64 % 2 ^ 256 = 64 by decide, Nat.shiftRight_eq_div_pow]
  rw [show (0 : U256).toNat = 0 from rfl, Nat.div_eq_zero_iff_lt (by decide)]
  constructor
  · intro lt
    have : P + n ≤ P ||| n ||| P + n := Nat.right_le_or
    omega
  · intro lt
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (by omega) (by omega)) lt

/-- Failure of the allocation test implies overflow in natural arithmetic,
even if the two input words would overflow a machine addition. -/
theorem overruns_exceeds (c : Ir.Context) (ρ : Ir.Vars) (p size : Ir.Expr)
    (over : (overruns p size).eval c ρ ≠ 0) :
    2 ^ 64 ≤ (p.eval c ρ).toNat + (size.eval c ρ).toNat := by
  apply Nat.le_of_not_gt
  intro fits
  apply over
  exact (overruns_eval c ρ p size (p.eval c ρ).toNat (size.eval c ρ).toNat
    (by simp) (by simp) (by omega)).mpr fits

end Omegyu.Compile.Codec
