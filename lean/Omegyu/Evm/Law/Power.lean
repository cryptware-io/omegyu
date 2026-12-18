import Omegyu.Evm.Law.Machine

/-! # The modular exponentiation invariant of EXP -/

namespace Omegyu.Evm.Op

/-- One turn of `expMod`: the result, the base and the exponent left. -/
private def squareStep (s : U256 × U256 × Nat) : U256 × U256 × Nat :=
  (if s.2.2 % 2 = 1 then s.1 * s.2.1 else s.1, s.2.1 * s.2.1, s.2.2 / 2)

private theorem mul_pow_mod (a c k m : Nat) : a * (c % m) ^ k % m = a * c ^ k % m := by
  rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

/-- The turns keep the result times the base to the exponent left. -/
private theorem squareStep_keeps (T : Nat) :
    ∀ (n k : Nat) (s : U256 × U256 × Nat),
      s.1.toNat * s.2.1.toNat ^ s.2.2 % 2 ^ 256 = T →
      let s' := (List.range' k n).foldl (fun s _ => squareStep s) s
      s'.1.toNat * s'.2.1.toNat ^ s'.2.2 % 2 ^ 256 = T ∧ s'.2.2 = s.2.2 / 2 ^ n
  | 0, _, s, h => ⟨h, by simp⟩
  | n + 1, k, (r, b, e), h => by
    rw [List.range'_succ, List.foldl_cons]
    have step : (squareStep (r, b, e)).1.toNat * (squareStep (r, b, e)).2.1.toNat ^
        (squareStep (r, b, e)).2.2 % 2 ^ 256 = T := by
      rw [← h]
      simp only [squareStep]
      have split : b.toNat ^ e = b.toNat ^ (e % 2) * (b.toNat * b.toNat) ^ (e / 2) := by
        rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add, Nat.mod_add_div]
      rw [split]
      split
      · rename_i odd
        rw [odd, Nat.pow_one, BitVec.toNat_mul, BitVec.toNat_mul, mul_pow_mod, Nat.mod_mul_mod,
          Nat.mul_assoc]
      · rename_i even
        rw [show e % 2 = 0 by omega, Nat.pow_zero, Nat.one_mul, BitVec.toNat_mul, mul_pow_mod]
    obtain ⟨keeps, left⟩ := squareStep_keeps T n (k + 1) (squareStep (r, b, e)) step
    refine ⟨keeps, ?_⟩
    rw [left]
    simp only [squareStep, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- The machine's `EXP` is the power modulo `2 ^ 256`. -/
theorem expMod_eq (x y : U256) : expMod x y = BitVec.ofNat 256 (x.toNat ^ y.toNat) := by
  have run : expMod x y =
      ((List.range' 0 256).foldl (fun s _ => squareStep s) (1, x, y.toNat)).1 := by
    unfold expMod
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range']
    rw [forIn_yield (g := fun _ s => squareStep s)]
    · rfl
    · intro a s
      simp only [squareStep]
      split <;> rename_i h <;> simp only [beq_iff_eq] at h <;> simp [h]
  obtain ⟨keeps, left⟩ := squareStep_keeps (x.toNat ^ y.toNat % 2 ^ 256) 256 0 (1, x, y.toNat)
    (by simp)
  rw [Nat.div_eq_of_lt y.isLt] at left
  simp only [left, Nat.pow_zero, Nat.mul_one] at keeps
  rw [run]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← keeps, Nat.mod_eq_of_lt (BitVec.isLt _)]

end Omegyu.Evm.Op
