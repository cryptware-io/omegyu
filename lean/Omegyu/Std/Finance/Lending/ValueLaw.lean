import Omegyu.Std.Finance.Lending.BorrowLaw
import Omegyu.Std.Finance.Lending.SupplyLaw

/-! # Supplier value and final debt retirement -/

namespace Omegyu.Std.Lending

/-- Compare the assets per share, including the virtual balances. -/
def Undiluted (a b : Accounts) :=
  (a.supplyAssets.toNat + standard.assets.toNat) *
    (b.supplyShares.toNat + standard.shares.toNat) ≤
  (b.supplyAssets.toNat + standard.assets.toNat) *
    (a.supplyShares.toNat + standard.shares.toNat)

variable {ledger : Settlement.Ledger} {c : Context} {s post : State}
  {who receiver : Address} {price assets shares limit x y : U256}

theorem Accrued.undiluted {a b d : Accounts} (step : Accrued c a b) (h : Undiluted b d) :
    Undiluted a d := by
  have units : b.supplyShares = a.supplyShares := by rw [step.rest]
  unfold Undiluted at h ⊢
  rw [units, step.supplied] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_add_right _ _) _)) h

theorem supply_value (trust : Trusted ledger c price)
    (ok : (contract.handler IMarket.supply.sig).run assets shares limit who c s =
      .ok ((x, y, ()), post)) : Undiluted (read s) (read post) := by
  obtain ⟨_, _, ⟨a, step, q, issue⟩, _⟩ := supplied trust ok
  apply step.undiluted
  unfold Undiluted
  rw [issue.assets, issue.shares]
  exact standard.mint_keeps_price _ _ _ _ q.pay

theorem withdrawal_value (trust : Trusted ledger c price)
    (ok : (contract.handler IMarket.withdraw.sig).run assets shares limit who receiver c s =
      .ok ((x, y, ()), post)) : Undiluted (read s) (read post) := by
  obtain ⟨_, _, ⟨a, step, q, burn⟩, _⟩ := withdrawn trust ok
  apply step.undiluted
  have assetsEq := burn.assets
  have sharesEq := burn.shares
  have enough := (standard.inverse.assetsUp_le_iff y.toNat x.toNat a.supplyShares.toNat
    a.supplyAssets.toNat).mpr q.receive
  have h := standard.burn_keeps_price x.toNat y.toNat a.supplyAssets.toNat a.supplyShares.toNat
    enough (by omega) (by omega)
  rw [← assetsEq, ← sharesEq, Nat.add_sub_cancel, Nat.add_sub_cancel] at h
  unfold Undiluted
  rw [← assetsEq, ← sharesEq]
  exact h

theorem final_payment (trust : Trusted ledger c price)
    (ok : (contract.handler IMarket.repay.sig).run 0 (read s).borrowShares limit who c s =
      .ok ((x, y, ()), post)) :
    x.toNat = (read s).borrowAssets.toNat + income c (read s) ∧
    (read post).borrowAssets = 0 ∧ (read post).borrowShares = 0 := by
  obtain ⟨_, _, ⟨a, step, _, live, q, closed⟩, _⟩ := repaid trust ok
  have units : (read s).borrowShares = a.borrowShares := by rw [step.rest]
  have full : y = a.borrowShares := by
    rcases q.price with ⟨zero, _⟩ | ⟨eq, _⟩
    · have positive := q.assets
      bv_omega
    · exact eq.symm.trans units
  subst y
  have paid := (q.full (BitVec.lt_def.mp live)).2 rfl
  have remaining := closed.shares
  have empty : (read post).borrowShares = 0 := by bv_omega
  exact ⟨by rw [paid, step.borrowed], closed.empty.mpr empty, empty⟩

end Omegyu.Std.Lending
