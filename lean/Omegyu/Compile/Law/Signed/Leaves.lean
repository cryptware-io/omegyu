import Omegyu.Compile.Law.Signed.Word

/-!
# Leaves of integers

A conversion reads the low word of its operand's leaves (`low_eval`), masks
it (`mask_toNat`) or extends limbs.  The number of limbs, the most
significant first, splits at its low word (`value_split`), at any drop
(`value_drop`) and complements (`value_not`).
-/

namespace Omegyu.Compile.Signed

open Wide (Reads value)

/-- The low word of leaves is the last of their values, and 0 for none. -/
theorem low_eval (ws : List Ir.Expr) (c : Ir.Context) (ρ : Ir.Vars) :
    (low ws).eval c ρ = (ws.map (·.eval c ρ)).getLastD 0 :=
  (List.getLastD_map (f := (·.eval c ρ)) (a := lit 0)).symm

theorem low_reads {n : Nat} {ws : List Ir.Expr} (h : ∀ e ∈ ws, Reads n e) : Reads n (low ws) := by
  have mem : ws.getLastD (lit 0) ∈ lit 0 :: ws := List.getLastD_mem_cons
  rcases List.mem_cons.1 mem with same | mem
  · show Reads n (ws.getLastD (lit 0))
    rw [same]
    exact Reads.lit _ _
  · exact h _ mem

/-- A masked word is the word modulo `2 ^ m`. -/
theorem mask_toNat (m : Nat) (e : Ir.Expr) (c : Ir.Context) (ρ : Ir.Vars) :
    ((mask m e).eval c ρ).toNat = (e.eval c ρ).toNat % 2 ^ m := by
  unfold mask
  split
  · next small =>
    have : 2 ^ m < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) small
    show ((e.eval c ρ) &&& BitVec.ofNat 256 (2 ^ m - 1)).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.and_two_pow_sub_one_eq_mod]
  · next big =>
    have : 2 ^ 256 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    have := (e.eval c ρ).isLt
    rw [Nat.mod_eq_of_lt (by omega)]

theorem mask_reads {n m : Nat} {e : Ir.Expr} (h : Reads n e) : Reads n (mask m e) := by
  unfold mask
  split
  · exact Reads.bin.2 ⟨h, Reads.lit _ _⟩
  · exact h

/-- A word's limbs are the word. -/
theorem value_single (w : U256) : value [w] = w.toNat := by
  simp [value]

/-- Limbs split at their low word. -/
theorem value_split {vs : List U256} (h : vs ≠ []) :
    value vs = value vs.dropLast * 2 ^ 256 + (vs.getLastD 0).toNat := by
  conv => lhs; rw [← List.dropLast_concat_getLast h]
  rw [Wide.value_append, value_single, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  rfl

/-- The low word of limbs is their number modulo a word. -/
theorem last_toNat {vs : List U256} (h : vs ≠ []) : (vs.getLastD 0).toNat = value vs % 2 ^ 256 := by
  rw [value_split h, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (vs.getLastD 0).isLt]

/-- Dropping the high limbs takes the number modulo the width of the rest. -/
theorem value_drop : (d : Nat) → (vs : List U256) →
    value (vs.drop d) = value vs % 2 ^ (256 * (vs.length - d))
  | 0, vs => by
    rw [List.drop_zero, Nat.sub_zero, Nat.mod_eq_of_lt (Wide.value_lt vs)]
  | _ + 1, [] => rfl
  | d + 1, w :: vs => by
    rw [List.drop_succ_cons, value_drop d vs, value, List.length_cons, Nat.add_sub_add_right]
    by_cases le : d ≤ vs.length
    · have split : 2 ^ (256 * vs.length) = 2 ^ (256 * (vs.length - d)) * 2 ^ (256 * d) := by
        rw [← Nat.pow_add, ← Nat.mul_add, Nat.sub_add_cancel le]
      rw [split, Nat.mul_left_comm, Nat.add_comm, Nat.add_mul_mod_self_left]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero, Nat.pow_zero, Nat.mod_one,
        Nat.mod_one]

/-- Complemented limbs make the complement of their number. -/
theorem value_not : (vs : List U256) →
    value (vs.map (~~~·)) = 2 ^ (256 * vs.length) - 1 - value vs
  | [] => rfl
  | w :: vs => by
    have ih := value_not vs
    have hw := w.isLt
    have hv := Wide.value_lt vs
    rw [List.map_cons, value, value, List.length_map, ih, BitVec.toNat_not, List.length_cons,
      Wide.pow_succ_width]
    generalize 2 ^ (256 * vs.length) = P at *
    have le := Nat.mul_le_mul_right P (show w.toNat ≤ 2 ^ 256 - 1 by omega)
    rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul] at *
    omega

end Omegyu.Compile.Signed
