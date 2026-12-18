import Omegyu.Compile.Law.Codec.Pad
import Omegyu.Compile.Law.Lower.StoredWorld

/-!
# Solidity storage headers for bytes and strings

The low bit selects the representation. Short strings have payload in
the high bytes and twice the length in the low byte. Long strings have
twice the length plus one in the whole word. A zero-length buffer may
end right after its length word, so the next memory word is arbitrary.
-/

namespace Omegyu.Compile.Sim.StorageHeader

open LowerM

theorem padded (bs : List UInt8) (short : bs.length < 32) :
    Bytes.toWord bs = BitVec.ofNat 256 (Bytes.toNat bs) <<< (256 - 8 * bs.length) := by
  have split : (List.range 32).map (fun i => bs.getD i 0) =
      bs ++ List.replicate (32 - bs.length) 0 := by
    apply List.ext_getElem (by simp; omega)
    intro i _ _
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    by_cases h : i < bs.length
    · rw [List.getElem_append_left h, List.getElem?_eq_getElem h]
      rfl
    · rw [List.getElem_append_right (by omega), List.getElem_replicate,
        List.getElem?_eq_none (by omega)]
      rfl
  have zero : Bytes.toNat (List.replicate (32 - bs.length) 0) = 0 :=
    (Codec.toNat_eq_zero _).mpr fun _ h => (List.mem_replicate.mp h).2
  have pow : (256 : Nat) ^ (32 - bs.length) = 2 ^ (256 - 8 * bs.length) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    congr 1
    omega
  rw [Bytes.toWord, split, Bytes.toNat_append, zero, Nat.add_zero, List.length_replicate,
    pow, ← Nat.shiftLeft_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and, show i - (256 - 8 * bs.length) < 256 by omega]
  by_cases h : i < 256 - 8 * bs.length
  · simp [h, show ¬ 256 ≤ i + 8 * bs.length by omega]
  · simp [h, show 256 ≤ i + 8 * bs.length by omega]

theorem low_zero {bs : List UInt8} (short : bs.length < 32) {i : Nat}
    (low : i < 256 - 8 * bs.length) : (Bytes.toWord bs).getLsbD i = false := by
  rw [padded bs short, BitVec.getLsbD_shiftLeft]
  simp [low]

theorem low_word {n i : Nat} (small : n < 256) (high : 8 ≤ i) :
    (BitVec.ofNat 256 n).getLsbD i = false := by
  have eq : n % 2 ^ 8 = n := Nat.mod_eq_of_lt small
  rw [BitVec.getLsbD_ofNat, ← eq, Nat.testBit_mod_two_pow]
  simp [Nat.not_lt.mpr high]

/-- The mask in the short writer discards every bit outside the payload. -/
theorem mask {bs : List UInt8} (short : bs.length < 32) (w : U256)
    (data : 0 < bs.length → w = Bytes.toWord bs) :
    w &&& ~~~((~~~(0 : U256)) >>> (8 * bs.length)) = Bytes.toWord bs := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, hi,
    decide_true, Bool.true_and]
  by_cases low : i < 256 - 8 * bs.length
  · simp [low_zero short low, show 8 * bs.length + i < 256 by omega]
  · simp [data (by omega), show ¬8 * bs.length + i < 256 by omega]

/-- Exactly the low byte survives the length mask. -/
theorem short_byte {bs : List UInt8} (short : bs.length < 32) :
    (Bytes.toWord bs ||| BitVec.ofNat 256 (2 * bs.length)) &&& 0xff =
      BitVec.ofNat 256 (2 * bs.length) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have maskBit : (0xff : U256).getLsbD i = decide (i < 8) := by
    change (BitVec.ofNat 256 (2 ^ 8 - 1)).getLsbD i = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi]
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, maskBit]
  by_cases low : i < 8
  · simp [low_zero short (i := i) (by omega), low]
  · simp [low_word (n := 2 * bs.length) (i := i) (by omega) (by omega), low]

/-- Clearing the low byte recovers exactly the padded payload. -/
theorem short_data {bs : List UInt8} (short : bs.length < 32) :
    ((Bytes.toWord bs ||| BitVec.ofNat 256 (2 * bs.length)) >>> 8) <<< 8 = Bytes.toWord bs := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]
  by_cases low : i < 8
  · simp [low_zero short (i := i) (by omega), low]
  · rw [show 8 + (i - 8) = i by omega]
    rw [low_word (n := 2 * bs.length) (i := i) (by omega) (by omega)]
    simp [low, hi]

variable {c : Ir.Context} {ρ : Ir.Vars} {h n w : Ir.Expr} {bs : List UInt8}

theorem shl_one {len : Nat} (at_ : n.eval c ρ = BitVec.ofNat 256 len) :
    (Ir.Expr.bin .shl (lit 1) n).eval c ρ = BitVec.ofNat 256 (2 * len) := by
  change n.eval c ρ <<< 1 = _
  rw [at_]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm]

theorem shr_one {len bit : Nat} (small : len < 2 ^ 64) (flag : bit ≤ 1)
    (at_ : h.eval c ρ = BitVec.ofNat 256 (2 * len + bit)) :
    (Ir.Expr.bin .shr (lit 1) h).eval c ρ = BitVec.ofNat 256 len := by
  change h.eval c ρ >>> 1 = _
  rw [at_]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem short_read (short : bs.length < 32)
    (at_ : h.eval c ρ = Bytes.toWord bs ||| BitVec.ofNat 256 (2 * bs.length)) :
    (Ir.Expr.bin .and h (lit 1)).eval c ρ = 0 ∧
    (Ir.Expr.bin .shr (lit 1) (.bin .and h (lit 0xff))).eval c ρ = BitVec.ofNat 256 bs.length ∧
    (Ir.Expr.bin .shl (lit 8) (.bin .shr (lit 8) h)).eval c ρ = Bytes.toWord bs := by
  have byte : (Ir.Expr.bin .and h (lit 0xff)).eval c ρ = BitVec.ofNat 256 (2 * bs.length) := by
    change h.eval c ρ &&& 0xff = _
    rw [at_, short_byte short]
  refine ⟨?_, shr_one (bit := 0) (by omega) (by decide) byte, ?_⟩
  · change h.eval c ρ &&& 1 = 0
    rw [show (1 : U256) = 0xff &&& 1 by decide, ← BitVec.and_assoc, at_, short_byte short]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1 : U256).toNat = 2 ^ 1 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    change _ = 0
    omega
  · change (h.eval c ρ >>> 8) <<< 8 = _
    rw [at_, short_data short]

theorem long_read (len : Nat) (small : len < 2 ^ 64)
    (at_ : h.eval c ρ = BitVec.ofNat 256 (2 * len + 1)) :
    (Ir.Expr.bin .and h (lit 1)).eval c ρ ≠ 0 ∧
    (Ir.Expr.bin .shr (lit 1) h).eval c ρ = BitVec.ofNat 256 len := by
  refine ⟨?_, shr_one small (by decide : 1 ≤ 1) at_⟩
  change h.eval c ρ &&& 1 ≠ 0
  rw [at_, Ne, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat,
    show (1 : U256).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  change ¬ _ = 0
  omega

theorem long_write {len : Nat} (at_ : n.eval c ρ = BitVec.ofNat 256 len) :
    (Ir.Expr.bin .add (.bin .shl (lit 1) n) (lit 1)).eval c ρ =
      BitVec.ofNat 256 (2 * len + 1) := by
  change (Ir.Expr.bin .shl (lit 1) n).eval c ρ + BitVec.ofNat 256 1 = _
  rw [shl_one at_, ← BitVec.ofNat_add]

theorem short_write (short : bs.length < 32) (at_ : n.eval c ρ = BitVec.ofNat 256 bs.length)
    (data : 0 < bs.length → w.eval c ρ = Bytes.toWord bs) :
    (Ir.Expr.bin .or
      (.bin .and w (.un .not (.bin .shr (.bin .shl (lit 3) n) (.un .not (lit 0)))))
      (.bin .shl (lit 1) n)).eval c ρ = Bytes.toWord bs ||| BitVec.ofNat 256 (2 * bs.length) := by
  have bits : ((Ir.Expr.bin .shl (lit 3) n).eval c ρ).toNat = 8 * bs.length := by
    change (n.eval c ρ <<< 3).toNat = _
    rw [at_, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  change w.eval c ρ &&& ~~~((~~~(0 : U256)) >>> ((Ir.Expr.bin .shl (lit 3) n).eval c ρ).toNat)
    ||| (Ir.Expr.bin .shl (lit 1) n).eval c ρ = _
  rw [bits, mask short _ data, shl_one at_]

end Omegyu.Compile.Sim.StorageHeader
