import Omegyu.Std.Finance.Interest.Kink
import Omegyu.Std.Finance.Lending.Risk
import Omegyu.Std.Security.Lock
import Omegyu.Std.Finance.Settlement

/-! # Isolated lending market

One loan asset, one collateral asset, a price feed, an LLTV and an
immutable utilization curve. Supply shares and debt shares belong to
independent ledgers. Positions never represent a transferable token.
-/

namespace Omegyu.Std.Lending

structure Parameters where
  loanToken : Address
  collateralToken : Address
  oracle : Address
  lltv : U256
  curve : Interest.Kink
  deriving Value

structure Totals where
  supplyAssets : U256
  supplyShares : U256
  borrowAssets : U256
  borrowShares : U256
  lastUpdate : U256
  deriving Value

structure Position where
  supplyShares : U256
  borrowShares : U256
  collateral : U256
  deriving Value

structure IOracle where
  price : View U256
  deriving Interface

/-- Specify either assets or shares. The limit is a minimum for the
amount received or a maximum for the amount paid, in the unspecified
unit. A liquidation specifies either the seizure or the debt shares. -/
structure IMarket where
  params : View Parameters
  market : View Totals
  position (account : Address) : View Position
  isAuthorized (owner delegate : Address) : View Bool
  borrowRate : View U256
  setAuthorization (delegate : Address) (enabled : Bool) : Call Unit
  accrueInterest : Call Unit
  supply (assets shares limit : U256) (beneficiary : Address) : Call Shares.Amounts
  withdraw (assets shares limit : U256) (owner receiver : Address) : Call Shares.Amounts
  borrow (assets shares limit : U256) (owner receiver : Address) : Call Shares.Amounts
  repay (assets shares limit : U256) (borrower : Address) : Call Shares.Amounts
  supplyCollateral (assets : U256) (beneficiary : Address) : Call Unit
  withdrawCollateral (assets : U256) (owner receiver : Address) : Call Unit
  liquidate (borrower : Address) (seized shares minSeized maxPaid : U256) : Call Shares.Amounts
  deriving Interface

inductive Error where
  | InvalidMarket
  | InvalidAccount
  | Unauthorized
  | ZeroAssets
  | Slippage
  | CapacityExceeded
  deriving Errors

inductive Event where
  | Authorization (owner delegate : Indexed Address) (enabled : Bool)
  | AccrueInterest (rate interest : U256)
  | Supply (caller beneficiary : Indexed Address) (assets shares : U256)
  | Withdraw (caller owner receiver : Indexed Address) (assets shares : U256)
  | Borrow (caller owner receiver : Indexed Address) (assets shares : U256)
  | Repay (caller borrower : Indexed Address) (assets shares : U256)
  | SupplyCollateral (caller beneficiary : Indexed Address) (assets : U256)
  | WithdrawCollateral (caller owner receiver : Indexed Address) (assets : U256)
  | Liquidate (caller borrower : Indexed Address) (paid shares seized loss lostShares : U256)
  deriving Events

end Omegyu.Std.Lending
