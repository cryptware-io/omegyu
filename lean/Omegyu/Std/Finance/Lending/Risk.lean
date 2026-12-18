import Omegyu.Std.Finance.Interest
import Omegyu.Std.Finance.Shares.Exchange

/-!
# Collateral and liquidation prices for an isolated market

The oracle quotes loan base units per collateral base unit scaled by
10^36. LLTV and incentive factors use 18 decimals. The liquidation
incentive uses Morpho Blue's 30% cursor and 15% maximum bonus.
-/

namespace Omegyu.Std.Lending.Risk

open Dsl Interest

inductive Error where
  | InvalidPrice
  | Healthy
  | InsufficientCollateral
  | InvalidLiquidation
  deriving Errors

def scale : U256 := 1000000000000000000000000000000000000
def cursor : U256 := 300000000000000000
def maximum : U256 := 1150000000000000000

/-- Use the same conservative valuation for borrowing and liquidation. -/
def credit : Formula [U256, U256, U256] U256 := fun collateral price lltv =>
  Math.mulDiv (Math.mulDiv collateral price scale) lltv wad

/-- Zero debt needs no division. -/
def owed : Formula [U256, U256, U256] U256 := fun shares debt total =>
  if shares == 0 then 0 else Math.mulDivUp shares debt total

def check (liquidating : Bool) : Action [U256, U256, U256, U256] Unit :=
    fun collateral price lltv liability => do
  require 0 < price else Error.revert .InvalidPrice
  let limit ← credit collateral price lltv
  if liquidating then
    require limit < liability else Error.revert .Healthy
  else
    require liability ≤ limit else Error.revert .InsufficientCollateral

def incentive : Action [U256] U256 := fun lltv => do
  let margin ← wad - lltv
  let haircut ← Math.mulDiv cursor margin wad
  let denominator ← wad - haircut
  let factor ← Math.mulDiv wad wad denominator
  (if factor ≤ maximum then factor else maximum)

/-- Choose exactly one of seized collateral and repaid debt shares.
Round the required payment up and the collateral reward down. -/
def auction : Action [U256, U256, U256, U256, U256, U256] Shares.Amounts :=
    fun seize repay price bonus debt total => do
  let fixed ← seize == 0
  require fixed != (repay == 0) else Error.revert .InvalidLiquidation
  let q ←
    if fixed then
      let value ← Math.mulDiv repay debt total
      let reward ← Math.mulDiv value bonus wad
      pure (Shares.Amounts.Expr.mk (Math.mulDiv reward scale price) repay)
    else
      let value ← Math.mulDivUp seize price scale
      let cost ← Math.mulDivUp value wad bonus
      pure (Shares.Amounts.Expr.mk seize (Math.mulDivUp cost total debt))
  require 0 < q.assets && 0 < q.shares else Error.revert .InvalidLiquidation
  return q

/-- Preserve a last unit against any remaining debt shares. A partial
repayment can round up to the entire debt. In that case only the part
above one base unit is discharged. -/
def remaining : Action [U256, U256, U256] U256 := fun debt paid sharesLeft => do
  require paid ≤ debt else Error.revert .InvalidLiquidation
  require sharesLeft != 0 || paid == debt else Error.revert .InvalidLiquidation
  (if sharesLeft == 0 then 0 else if paid < debt then debt - paid else 1)

end Omegyu.Std.Lending.Risk
