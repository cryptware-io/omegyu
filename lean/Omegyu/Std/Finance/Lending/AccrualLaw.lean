import Omegyu.Std.Finance.Lending.CoreLaw

/-! # Kink-priced interest on the pre-action balances -/

namespace Omegyu.Std.Lending

open Interest

def income (c : Context) (a : Accounts) : Nat :=
  amount a.borrowAssets.toNat (rateAt (params c) a)
    (c.timestamp.toNat - a.lastUpdate.toNat)

structure Accrued (c : Context) (a b : Accounts) : Prop where
  time : a.lastUpdate ≤ c.timestamp
  updated : b.lastUpdate = c.timestamp
  supplied : b.supplyAssets.toNat = a.supplyAssets.toNat + income c a
  borrowed : b.borrowAssets.toNat = a.borrowAssets.toNat + income c a
  rest : b = { a with lastUpdate := c.timestamp, supplyAssets := b.supplyAssets, borrowAssets := b.borrowAssets }

theorem Accrued.cash {c a b} (step : Accrued c a b) :
    b.supplyAssets.toNat - b.borrowAssets.toNat =
      a.supplyAssets.toNat - a.borrowAssets.toNat := by
  rw [step.borrowed, step.supplied]
  omega

theorem Accrued.funded {c a b} (step : Accrued c a b)
    (liquid : a.borrowAssets ≤ a.supplyAssets) : b.borrowAssets ≤ b.supplyAssets := by
  rw [BitVec.le_def, step.supplied, step.borrowed]
  exact Nat.add_le_add_right (BitVec.le_def.mp liquid) _

theorem Accrued.idle {c : Context} {a : Accounts} (same : a.lastUpdate = c.timestamp) :
    Accrued c a a := by
  have zero : income c a = 0 := by simp [income, same, zero_time]
  exact ⟨by rw [same]; exact BitVec.le_refl _, same, by rw [zero, Nat.add_zero],
    by rw [zero, Nat.add_zero], by rw [← same]⟩

variable {c : Context} {s post : State} {ρ : Ty} {k : Unit → Stmt Ty.denote Parameters ρ}
  {z : ρ.denote}

theorem accrue_ok
    (ok : (accrue ρ k).run c s = .ok (z, post)) :
    ∃ after, Accrued c (read s) (read after) ∧ after.others = s.others ∧
      (k ()).run c after = .ok (z, post) := by
  simp only [accrue, bind] at ok
  simp only [book, evm_simp] at ok
  simp [evm_simp] at ok
  obtain ⟨_, after, result, run⟩ := ok
  rcases result with ⟨_, _, ⟨time, rfl⟩, priced⟩ | ⟨eq, rfl⟩
  · have curve : (Parameters.Expr.curve (.var ((Ty.of Parameters).decode c.immutables))).eval c =
        .ok (toVal (params c).curve) := rfl
    obtain ⟨_, rate, rateEq, calculated⟩ := Kink.rate_ok curve priced
    obtain ⟨add, value, done⟩ := earned_ok calculated
    simp only [evm_simp] at done
    simp at done
    clear priced calculated
    obtain ⟨_, ⟨fa, rfl⟩, _, _, ⟨fb, rfl⟩, writes⟩ := done
    change (read s).lastUpdate.toNat ≤ c.timestamp.toNat at time
    change rate.toNat = rateAt (params c) (read s) at rateEq
    change add.toNat = amount (read s).borrowAssets.toNat rate.toNat
      (c.timestamp - (read s).lastUpdate).toNat at value
    have elapsed : (c.timestamp - (read s).lastUpdate).toNat =
        c.timestamp.toNat - (read s).lastUpdate.toNat := by bv_omega
    rw [elapsed, rateEq] at value
    change add.toNat = income c (read s) at value
    refine ⟨after, ⟨BitVec.le_def.mpr time, ?_, ?_, ?_, ?_⟩, ?_, run⟩
    all_goals rw [← writes]
    · simp [read_eq, evm_simp]
    · rw [← value]
      simp [read_eq, evm_simp, BitVec.toNat_add]
      exact fa
    · rw [← value]
      simp [read_eq, evm_simp, BitVec.toNat_add]
      exact fb
    · simp [read_eq, evm_simp]
    · rfl
  · exact ⟨_, Accrued.idle eq, rfl, run⟩

theorem accrued (ok : (contract.handler IMarket.accrueInterest.sig).run c s = .ok ((), post)) :
    Accrued c (read s) (read post) ∧ post.others = s.others ∧
      post.get Lock.default.place = false := by
  obtain ⟨_, free, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IMarket.accrueInterest.sig.implement accrue) (by decide) (args := ()) (value := ()) ok
  change accrue.toUnit.run c _ = _ at ran
  unfold Code.toUnit at ran
  obtain ⟨after, outcome, external, rest⟩ := accrue_ok ran
  simp [evm_simp] at rest
  subst mid
  have first : read (s.set Lock.default.place true) = read s := same rfl
  have last : read (after.set Lock.default.place false) = read after := same rfl
  rw [first] at outcome
  rw [last]
  exact ⟨outcome, external, free⟩

end Omegyu.Std.Lending
