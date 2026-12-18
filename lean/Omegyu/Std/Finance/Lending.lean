import Omegyu.Dsl.Budgets
import Omegyu.Std.Finance.Lending.Operations

/-! # A permissionless, isolated market with utilization-based interest -/

namespace Omegyu.Std.Lending

open Dsl

def impl : IMarket.Impl where
  params := immutable Parameters
  market := market
  position := position
  isAuthorized owner delegate := book.grants[owner][delegate].load
  borrowRate := borrowRate
  setAuthorization := setAuthorization
  accrueInterest := accrue
  supply := supply
  withdraw := withdraw
  borrow := borrow
  repay := repay
  supplyCollateral := supplyCollateral
  withdrawCollateral := withdrawCollateral
  liquidate := liquidate

set_option maxHeartbeats 8000000 in
def contract : RestrictedContract :=
  impl.module.deployed "Lending" init
    |>.around Lock.all
    |>.restrict fun (p : Parameters) =>
      .methods p.oracle [IOracle.price.sig] ∪ Settlement.surface [p.loanToken, p.collateralToken]

def certified := certify_contract contract [
  .method IMarket.borrowRate.sig (.total 6_000),
  .method IMarket.accrueInterest.sig (.total 71_000) ] (fuel := 4096)

end Omegyu.Std.Lending
