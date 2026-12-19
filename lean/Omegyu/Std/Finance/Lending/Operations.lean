import Omegyu.Std.Finance.Lending.Accounting

/-! # Supply, debt and collateral operations -/

namespace Omegyu.Std.Lending

open Dsl

def supply : IMarket.supply.Handler.Given Parameters := fun assets shares limit beneficiary => do
  account beneficiary
  accrue
  let supplied ← book.supplyAssets.load
  let issued ← book.supplyShares.load
  let q ← Shares.exchange standard .pay assets shares supplied issued
  protect .pay assets limit q
  let next ← supplied + q.assets
  let units ← issued + q.shares
  require next ≤ maxAssets && units ≤ maxShares else Error.revert .CapacityExceeded
  book.supplyAssets ≔ next
  book.supplyShares ≔ units
  book.deposits[beneficiary] += q.shares
  let p ← immutable
  Settlement.collect p.loanToken q.assets
  Event.emit (.Supply caller beneficiary q.assets q.shares)
  return q

def withdraw : IMarket.withdraw.Handler.Given Parameters :=
    fun assets shares limit owner receiver => do
  authorize owner receiver
  accrue
  let supplied ← book.supplyAssets.load
  let issued ← book.supplyShares.load
  let q ← Shares.exchange standard .receive assets shares supplied issued
  protect .receive assets limit q
  let next ← supplied - q.assets
  available next (← book.borrowAssets.load)
  book.deposits[owner] -= q.shares
  book.supplyShares ≔ issued - q.shares
  book.supplyAssets ≔ next
  let p ← immutable
  Settlement.pay .contract p.loanToken receiver q.assets
  Event.emit (.Withdraw caller owner receiver q.assets q.shares)
  return q

def borrow : IMarket.borrow.Handler.Given Parameters :=
    fun assets shares limit owner receiver => do
  authorize owner receiver
  accrue
  let borrowed ← book.borrowAssets.load
  let issued ← book.borrowShares.load
  let q ← Shares.debt standard .receive assets shares borrowed issued
  protect .receive assets limit q
  let next ← borrowed + q.assets
  available (← book.supplyAssets.load) next
  book.borrowAssets ≔ next
  book.borrowShares ≔ issued + q.shares
  book.debts[owner] += q.shares
  solvent owner
  let p ← immutable
  Settlement.pay .contract p.loanToken receiver q.assets
  Event.emit (.Borrow caller owner receiver q.assets q.shares)
  return q

def repay : IMarket.repay.Handler.Given Parameters := fun assets shares limit borrower => do
  account borrower
  accrue
  let borrowed ← book.borrowAssets.load
  let issued ← book.borrowShares.load
  let q ← Shares.debt standard .pay assets shares borrowed issued
  protect .pay assets limit q
  let left ← issued - q.shares
  let next ← Risk.remaining borrowed q.assets left
  book.debts[borrower] -= q.shares
  book.borrowShares ≔ left
  book.borrowAssets ≔ next
  let p ← immutable
  Settlement.collect p.loanToken q.assets
  Event.emit (.Repay caller borrower q.assets q.shares)
  return q

def supplyCollateral : IMarket.supplyCollateral.Handler.Given Parameters :=
    fun assets beneficiary => do
  account beneficiary
  require 0 < assets else Error.revert .ZeroAssets
  book.pledges[beneficiary] += assets
  let p ← immutable
  Settlement.collect p.collateralToken assets
  Event.emit (.SupplyCollateral caller beneficiary assets)

def withdrawCollateral : IMarket.withdrawCollateral.Handler.Given Parameters :=
    fun assets owner receiver => do
  authorize owner receiver
  require 0 < assets else Error.revert .ZeroAssets
  accrue
  book.pledges[owner] -= assets
  solvent owner
  let p ← immutable
  Settlement.pay .contract p.collateralToken receiver assets
  Event.emit (.WithdrawCollateral caller owner receiver assets)

/-- A liquidator chooses exactly one of collateral to seize or debt
shares to retire. Only the debt remaining when all collateral is gone
may be charged to suppliers. The cash balance is unaffected by that
write-off. Return the actual payment and paid shares. -/
def liquidate : IMarket.liquidate.Handler.Given Parameters :=
    fun borrower seized shares minSeized maxPaid => do
  account borrower
  accrue
  let p ← immutable
  let debt ← book.borrowAssets.load
  let total ← book.borrowShares.load
  let units ← book.debts[borrower].load
  let pledge ← book.pledges[borrower].load
  let price ← (IOracle.Handle.mk p.oracle).price
  let liability ← Risk.owed units debt total
  Risk.check true pledge price p.lltv liability
  let bonus ← Risk.incentive p.lltv
  let q ← Risk.auction seized shares price bonus debt total
  let paid ← Math.mulDivUp q.shares debt total
  require minSeized ≤ q.assets && paid ≤ maxPaid else Error.revert .Slippage
  let collateral ← pledge - q.assets
  let outstanding ← units - q.shares
  let live ← total - q.shares
  let rest ← Risk.remaining debt paid live
  let lost ← (if collateral == 0 then outstanding else 0)
  let written ← Risk.owed lost rest live
  let finalShares ← live - lost
  let finalDebt ← Risk.remaining rest written finalShares
  let loss ← rest - finalDebt
  book.pledges[borrower] ≔ collateral
  book.debts[borrower] ≔ outstanding - lost
  book.borrowShares ≔ finalShares
  book.borrowAssets ≔ finalDebt
  book.supplyAssets -= loss
  Settlement.collect p.loanToken paid
  Settlement.pay .contract p.collateralToken caller q.assets
  Event.emit (.Liquidate caller borrower paid q.shares q.assets loss lost)
  return .mk paid q.shares

end Omegyu.Std.Lending
