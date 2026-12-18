import Omegyu.Std.Finance.Shares

/-!
# Trading assets for shares in either direction

The party paying assets is charged at least the exact price. The party
receiving assets gets at most the exact price. Set exactly one of the
two amounts and the contract calculates the other. A quote with either
leg worth less than one base unit is refused.
-/

namespace Omegyu.Std.Shares

open Dsl

inductive Flow where
  | pay
  | receive

structure Amounts where
  assets : U256
  shares : U256
  deriving Value

inductive Error where
  | InconsistentInput
  | Dust
  deriving Errors

/-- Supply and repay pay assets. Withdraw and borrow receive assets.
The direction is selected when installing a handler. -/
def fill (flow : Flow) : Action [U256, U256, U256, U256] Amounts :=
    fun assets shares totalAssets totalShares => do
  let byShares ← assets == 0
  require byShares != (shares == 0) else Error.revert .InconsistentInput
  let q ← if byShares then
    pure (Amounts.Expr.mk (match flow with
      | .pay => Math.mulDivUp shares totalAssets totalShares
      | .receive => Math.mulDiv shares totalAssets totalShares) shares)
  else
    pure (Amounts.Expr.mk assets (match flow with
      | .pay => Math.mulDiv assets totalShares totalAssets
      | .receive => Math.mulDivUp assets totalShares totalAssets))
  require 0 < q.assets && 0 < q.shares else Error.revert .Dust
  return q

/-- A supplier's quote always includes the virtual balances. -/
def exchange (v : Virtual) (flow : Flow) : Action [U256, U256, U256, U256] Amounts :=
    fun assets shares totalAssets totalShares => do
  let a ← totalAssets + v.assets
  let b ← totalShares + v.shares
  fill flow assets shares a b

/-- Start debt at the configured exchange rate. Once there is debt,
all shares together are liable for exactly the outstanding assets. -/
def debt (initial : Virtual) (flow : Flow) : Action [U256, U256, U256, U256] Amounts :=
    fun assets shares totalAssets totalShares => do
  let empty ← totalShares == 0
  require empty == (totalAssets == 0) else Error.revert .InconsistentInput
  let a ← (if empty then initial.assets else totalAssets)
  let b ← (if empty then initial.shares else totalShares)
  fill flow assets shares a b

end Omegyu.Std.Shares
