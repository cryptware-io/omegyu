import Omegyu.Std.Finance.Lending.MarketLaw

/-! # Custody of borrower collateral -/

namespace Omegyu.Std.Lending

open Settlement

variable {ledger : Ledger} {c : Context} {price : U256} {s post : State}
  {assets : U256} {beneficiary owner receiver : Address}

/-- Pledges can be posted for another account. The payer acquires no
power over that account. This action changes no loan or share balance. -/
theorem pledged (trust : Trusted ledger c price)
    (ok : (contract.handler IMarket.supplyCollateral.sig).run assets beneficiary c s = .ok ((), post)) :
    ValidAccount c beneficiary ∧ 0 < assets ∧
    ((read post).pledges beneficiary).toNat = ((read s).pledges beneficiary).toNat + assets.toNat ∧
    read post = { read s with
      pledges := Function.update (read s).pledges beneficiary ((read post).pledges beneficiary) } ∧
    Balances ledger c s post [⟨.caller, (params c).collateralToken, c.self, assets⟩] ∧
    post.logs.head? = some ⟨Event.SupplyCollateral.decl, (c.caller, beneficiary, assets, ())⟩ ∧
    post.get Lock.default.place = false := by
  obtain ⟨_, free, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IMarket.supplyCollateral.sig.implement supplyCollateral) (by decide)
    (args := (assets, beneficiary, ())) (value := ()) ok
  change (supplyCollateral (.var assets) (.var beneficiary)).toUnit.run c _ = _ at ran
  simp only [supplyCollateral, Code.toUnit, bind] at ran
  obtain ⟨valid, rest⟩ := account_ok ran
  simp only [collect, book, evm_simp] at rest
  simp at rest
  obtain ⟨pos, _, ⟨fit, rfl⟩, move⟩ := rest
  simp only [Parameters.Expr.collateralToken, evm_simp] at move
  erw [pay_ok] at move
  simp only [evm_simp, Values.get] at move
  simp at move
  obtain ⟨after, ack, rfl⟩ := move
  obtain ⟨st, _, _, money⟩ := trust.collateral.transfer _ _ _ rfl ack
  refine ⟨valid, pos, ?_, ?_, money.frame rfl rfl, rfl, free⟩
  all_goals erw [same st]
  · simp [read_eq, evm_simp, Lock.default, BitVec.toNat_add]
    exact fit
  · simp [read_eq, evm_simp, Lock.default]
    funext i
    simp [Function.update]

theorem released (trust : Trusted ledger c price)
    (ok : (contract.handler IMarket.withdrawCollateral.sig).run assets owner receiver c s = .ok ((), post)) :
    Authorized c (read s) owner receiver ∧ 0 < assets ∧
    (∃ a, Accrued c (read s) a ∧
      ((read post).pledges owner).toNat + assets.toNat = (a.pledges owner).toNat ∧
      read post = { a with pledges := Function.update a.pledges owner ((read post).pledges owner) }) ∧
    Healthy (params c) price (read post) owner ∧
    Balances ledger c s post [⟨.contract, (params c).collateralToken, receiver, assets⟩] ∧
    post.logs.head? = some ⟨Event.WithdrawCollateral.decl, (c.caller, owner, receiver, assets, ())⟩ ∧
    post.get Lock.default.place = false := by
  obtain ⟨_, free, mid, ran, rfl⟩ := Lock.all_write Lock.default
    (IMarket.withdrawCollateral.sig.implement withdrawCollateral) (by decide)
    (args := (assets, owner, receiver, ())) (value := ()) ok
  change (withdrawCollateral (.var assets) (.var owner) (.var receiver)).toUnit.run c _ = _ at ran
  simp only [withdrawCollateral, Code.toUnit, bind] at ran
  obtain ⟨auth, rest⟩ := authorize_ok ran
  simp only [evm_simp] at rest
  simp at rest
  obtain ⟨pos, next⟩ := rest
  obtain ⟨t, interest, foreign, reduced⟩ := accrue_ok next
  simp only [book, evm_simp] at reduced
  simp at reduced
  obtain ⟨_, ⟨fit, rfl⟩, solv⟩ := reduced
  obtain ⟨safe, move⟩ := solvent_ok trust solv
  simp only [Parameters.Expr.collateralToken, evm_simp] at move
  erw [pay_ok] at move
  simp only [evm_simp, Values.get] at move
  simp at move
  obtain ⟨after, ack, rfl⟩ := move
  obtain ⟨st, _, _, money⟩ := trust.collateral.transfer _ _ _ rfl ack
  refine ⟨auth, pos, ⟨_, interest, ?_, ?_⟩, ?_, money.frame foreign.symm rfl, rfl, free⟩
  all_goals erw [same st]
  · simp [read_eq, evm_simp, -BitVec.toNat_sub]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr fit), Nat.sub_add_cancel fit]
  · simp [read_eq, evm_simp]
    funext i
    simp [Function.update]
  · exact safe

end Omegyu.Std.Lending
