import Omegyu.Compile.Law.Codec.Words
import Omegyu.Compile.Law.Codec.Small
import Omegyu.Compile.Law.Wide.Limbs

/-!
# A word of a one-word type

`leaf_valid`: a word passes `leafOk`, the check `validated` makes, exactly
when it is the word of a value of its type (`Ty.encode`).  `wide_limbs`:
any words are the limbs of a wide integer.
-/

namespace Omegyu.Compile.Codec

theorem shr_zero_iff (x : U256) (k : Nat) : x >>> k = 0 ↔ x.toNat < 2 ^ k := by
  rw [← BitVec.toNat_inj]
  simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)]

theorem exists_setWidth_iff {n : Nat} (le : n ≤ 256) (x : U256) :
    (∃ v : BitVec n, x = v.setWidth 256) ↔ x.toNat < 2 ^ n := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) le))]
    exact v.isLt
  · intro lt
    refine ⟨x.setWidth n, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt lt,
      Nat.mod_eq_of_lt x.isLt]

theorem signExtend_setWidth {n : Nat} (le : n ≤ 256) (v : BitVec n) :
    (v.signExtend 256).setWidth n = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 256 by omega]

theorem shl_zero_iff (x : U256) (k : Nat) (lt : k < 256) :
    x <<< k = 0 ↔ ∃ v : BitVec k, x = v.setWidth 256 <<< (256 - k) := by
  constructor
  · intro zero
    refine ⟨(x >>> (256 - k)).setWidth k, ?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have bit := congrArg (fun y : U256 => y.getLsbD (i + k)) zero
    simp only [BitVec.getLsbD_shiftLeft] at bit
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    by_cases low : i < 256 - k
    · have h : x.getLsbD i = false := by
        simpa [show i + k < 256 by omega] using bit
      simp [h, low]
    · have : i - (256 - k) < k := by omega
      simp [low, this, hi, show 256 - k + (i - (256 - k)) = i by omega]
      omega
  · rintro ⟨v, rfl⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases a : i < k
    · simp [a]
    · have b : i - k < 256 - k := by omega
      simp [a, b]

/-- The types of one word, each its own leaf. -/
def isWord : Ty → Bool
  | .uint _ | .int _ | .address | .bool | .fixed _ => true
  | .tuple _ _ | .bytes | .string | .array _ | .vector _ _ _ | .wide _ | .sum _ _ _ => false

/-- A word of a one-word type is valid exactly when it encodes a value. -/
theorem leaf_valid (τ : Ty) (w : U256) (word : isWord τ = true) :
    leafOk τ w = true ↔ ∃ v, [w] = τ.encode v := by
  cases τ with
  | uint n =>
    show (if n.val < 256 then w >>> n.val == 0 else true) = true ↔
      ∃ v : BitVec n.val, [w] = [v.setWidth 256]
    simp only [List.cons.injEq, and_true]
    rw [exists_setWidth_iff (by omega)]
    split
    · simp only [beq_iff_eq]; exact shr_zero_iff w n.val
    · next h =>
      simp only [show n.val = 256 by omega, true_iff]
      exact w.isLt
  | int n =>
    show (if n.val < 256 then w == (w.setWidth n.val).signExtend 256 else true) = true ↔
      ∃ v : BitVec n.val, [w] = [v.signExtend 256]
    simp only [List.cons.injEq, and_true]
    split
    · simp only [beq_iff_eq]
      constructor
      · intro h; exact ⟨_, h⟩
      · rintro ⟨v, rfl⟩
        rw [signExtend_setWidth (by omega)]
    · next big =>
      simp only [true_iff]
      refine ⟨w.setWidth n.val, ?_⟩
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have : i < n.val := by omega
      simp [BitVec.getElem_signExtend, BitVec.getElem_setWidth, this,
        BitVec.getLsbD_eq_getElem hi]
  | address =>
    show (w >>> 160 == 0) = true ↔ ∃ v : BitVec 160, [w] = [v.setWidth 256]
    simp only [List.cons.injEq, and_true, beq_iff_eq]
    rw [exists_setWidth_iff (by omega)]
    exact shr_zero_iff w 160
  | bool =>
    show (w >>> 1 == 0) = true ↔ ∃ b : Bool, [w] = [if b then 1 else 0]
    simp only [List.cons.injEq, and_true, beq_iff_eq, shr_zero_iff]
    constructor
    · intro lt
      rcases (show w.toNat = 0 ∨ w.toNat = 1 by omega) with h | h
      · exact ⟨false, BitVec.eq_of_toNat_eq (by simp [h])⟩
      · exact ⟨true, BitVec.eq_of_toNat_eq (by simp [h])⟩
    · rintro ⟨b, rfl⟩
      cases b <;> simp
  | fixed n =>
    show (if n.val < 32 then w <<< (8 * n.val) == 0 else true) = true ↔
      ∃ v : BitVec (8 * n.val), [w] = [v.setWidth 256 <<< (256 - 8 * n.val)]
    simp only [List.cons.injEq, and_true]
    split
    · next small =>
      simp only [beq_iff_eq]
      exact shl_zero_iff w (8 * n.val) (by omega)
    · next big =>
      simp only [true_iff]
      have : n.val = 32 := by omega
      refine ⟨w.setWidth (8 * n.val), ?_⟩
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [this, hi]
  | wide | tuple | vector | sum | bytes | string | array => cases word

/-- Every word is valid for a full word. -/
theorem leafOk_u256 (w : U256) : leafOk .u256 w = true := rfl

theorem leavesOk_u256 : (ws : List U256) → (n : Nat) →
    leavesOk (List.replicate n .u256) ws = true
  | [], 0 | [], _ + 1 | _ :: _, 0 => rfl
  | _ :: ws, n + 1 => leavesOk_u256 ws n

/-- Any `k + 2` words are the limbs of a wide integer. -/
theorem wide_limbs (k : Nat) (ws : List U256) (len : ws.length = k + 2) :
    ∃ v, ws = (Ty.wide k).encode v := by
  refine ⟨BitVec.ofNat _ (Wide.value ws), ?_⟩
  show ws = Limbs.ofNat (k + 2) (BitVec.ofNat _ (Wide.value ws)).toNat
  have lt := Wide.value_lt ws
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [len] at lt; exact lt), ← len,
    Wide.ofNat_value]

end Omegyu.Compile.Codec
