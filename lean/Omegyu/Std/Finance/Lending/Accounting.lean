import Omegyu.Std.Finance.Lending.Interface

/-! # Lending market accounts, pricing, permissions and settlement -/

namespace Omegyu.Std.Lending

open Dsl

structure Accounts where
  supplyAssets : U256
  supplyShares : U256
  borrowAssets : U256
  borrowShares : U256
  lastUpdate : U256
  deposits : Address → U256
  debts : Address → U256
  pledges : Address → U256
  grants : Address → Address → Bool
  deriving Storable

def book : StoreOf Accounts := Store.root _

def init : Constructor [Parameters] Parameters := fun p => do
  require p.loanToken != p.collateralToken else Error.revert .InvalidMarket
  require p.loanToken != 0 && p.collateralToken != 0 && p.oracle != 0 else Error.revert .InvalidMarket
  require 0 < p.lltv && p.lltv < Interest.wad else Error.revert .InvalidMarket
  Interest.Kink.validate p.curve
  let loan ← hasCode p.loanToken
  let collateral ← hasCode p.collateralToken
  let oracle ← hasCode p.oracle
  require loan && collateral && oracle else Error.revert .InvalidMarket
  book.lastUpdate ≔ timestamp
  return p

def market : IMarket.market.Handler := do
  return .mk (← book.supplyAssets.load) (← book.supplyShares.load)
    (← book.borrowAssets.load) (← book.borrowShares.load) (← book.lastUpdate.load)

def position : IMarket.position.Handler := fun account => do
  return .mk (← book.deposits[account].load) (← book.debts[account].load)
    (← book.pledges[account].load)

def account : Action [Address] Unit := fun who => do
  require who != 0 && who != self else Error.revert .InvalidAccount

def setAuthorization : IMarket.setAuthorization.Handler := fun delegate enabled => do
  account caller
  account delegate
  book.grants[caller][delegate] ≔ enabled
  Event.emit (.Authorization caller delegate enabled)

def authorize : Action [Address, Address] Unit := fun owner receiver => do
  account owner
  account receiver
  if caller != owner then
    require (← book.grants[owner][caller].load) else Error.revert .Unauthorized

def standard : Shares.Virtual := .standard

def maxAssets : U256 := BitVec.ofNat 256 (2 ^ 256 - 2)
def maxShares : U256 := BitVec.ofNat 256 (2 ^ 256 - 1 - 1000000)

def available : Action [U256, U256] Unit := fun supplied borrowed => do
  require borrowed ≤ supplied else Interest.Kink.Error.revert .InsufficientLiquidity

def borrowRate : IMarket.borrowRate.Handler.Given Parameters := do
  let p ← immutable
  Interest.Kink.rate p.curve (← book.supplyAssets.load) (← book.borrowAssets.load)

/-- Entire gross interest goes to suppliers. The time and utilization
are both observed before the user action changes either balance. -/
def accrue : IMarket.accrueInterest.Handler.Given Parameters := do
  let last ← book.lastUpdate.load
  if last != timestamp then
    let elapsed ← timestamp - last
    let p ← immutable
    let supplied ← book.supplyAssets.load
    let borrowed ← book.borrowAssets.load
    let rate ← Interest.Kink.rate p.curve supplied borrowed
    let income ← Interest.earned borrowed rate elapsed
    let next ← supplied + income
    require next ≤ maxAssets else Error.revert .CapacityExceeded
    book.supplyAssets ≔ next
    book.borrowAssets ≔ borrowed + income
    book.lastUpdate ≔ timestamp
    Event.emit (.AccrueInterest rate income)

def protect (flow : Shares.Flow) : Action [U256, U256, Shares.Amounts] Unit :=
    fun requestedAssets limit q => do
  let fixed ← requestedAssets == 0
  match flow with
  | .pay =>
    require (if fixed then q.assets ≤ limit else limit ≤ q.shares) else
      Error.revert .Slippage
  | .receive =>
    require (if fixed then limit ≤ q.assets else q.shares ≤ limit) else
      Error.revert .Slippage

/-- Price only live liabilities. A borrower can recover unencumbered
collateral even during an oracle outage. -/
def solvent : Action.Given Parameters [Address] Unit := fun owner => do
  let shares ← book.debts[owner].load
  if shares != 0 then
    let p ← immutable
    let liability ← Risk.owed shares (← book.borrowAssets.load) (← book.borrowShares.load)
    let price ← (IOracle.Handle.mk p.oracle).price
    Risk.check false (← book.pledges[owner].load) price p.lltv liability

end Omegyu.Std.Lending
