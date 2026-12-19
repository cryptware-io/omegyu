import Omegyu.Std.Finance.Interest
import Omegyu.Std.Math.Law
import Omegyu.Logic.Simp

/-! # Rounded compounding in base units

Mutations with passing controls on 2026-12-14. Adding the rate to the
duration, changing either numerator or counting the second term twice
broke `compounded_ok`. Rounding up or charging the rate instead of the
outstanding debt broke `earned_ok`. Adding the debt to the factor in
the specification broke `zero_time` and the refinement proof.
-/

namespace Omegyu.Std.Interest

def factor (rate elapsed : Nat) : Nat :=
  let x := rate * elapsed
  let y := x * x / (2 * 10 ^ 18)
  x + y + y * x / (3 * 10 ^ 18)

def amount (debt rate elapsed : Nat) : Nat := debt * factor rate elapsed / 10 ^ 18

theorem zero_time (debt rate : Nat) : amount debt rate 0 = 0 := by
  simp [amount, factor]

theorem zero_rate (debt elapsed : Nat) : amount debt 0 elapsed = 0 := by
  simp [amount, factor]

theorem covers_simple (debt rate elapsed : Nat) :
    debt * (rate * elapsed) / 10 ^ 18 ≤ amount debt rate elapsed := by
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

variable {ι : Operand} {c : Context} {s post : State} {ρ : Ty}
  {k : Expr Ty.denote .u256 → Stmt Ty.denote ι ρ}
  {debt rate elapsed : U256} {r : ρ.denote}

theorem compounded_ok (ok : (compounded (.var rate) (.var elapsed) ρ k).run c s = .ok (r, post)) :
    ∃ z : U256, z.toNat = factor rate.toNat elapsed.toNat ∧
      (k (.var z)).run c s = .ok (r, post) := by
  simp only [compounded, evm_simp] at ok
  simp at ok
  obtain ⟨_, ⟨first, rfl⟩, y, second, z, third, _, ⟨xy, rfl⟩, _, ⟨sum, rfl⟩, run⟩ := ok
  refine ⟨_, ?_, run⟩
  have sy := (Math.mulDiv_ok rfl rfl rfl second).2
  have sz := (Math.mulDiv_ok rfl rfl rfl third).2
  erw [BitVec.toNat_add, Nat.mod_eq_of_lt sum, BitVec.toNat_add, Nat.mod_eq_of_lt xy,
    sz, sy, BitVec.toNat_mul, Nat.mod_eq_of_lt first]
  rfl

theorem earned_ok (ok : (earned (.var debt) (.var rate) (.var elapsed) ρ k).run c s = .ok (r, post)) :
    ∃ z : U256, z.toNat = amount debt.toNat rate.toNat elapsed.toNat ∧
      (k (.var z)).run c s = .ok (r, post) := by
  unfold earned at ok
  simp only [Code.bind_apply, val, Code.stmt] at ok
  obtain ⟨f, price, rest⟩ := compounded_ok ok
  rw [Stmt.run, Stmt.run, Except.bind_eq_ok] at rest
  simp only [evm_simp] at rest
  simp at rest
  obtain ⟨z, _, ⟨_, mul, rfl, rfl⟩, run⟩ := rest
  refine ⟨_, ?_, run⟩
  rw [(Math.mulDiv_ok rfl rfl rfl mul).2, price]
  rfl

end Omegyu.Std.Interest
