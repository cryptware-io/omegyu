import Omegyu.Std.ERC.Interfaces.ERC20
import Omegyu.Std.Security.Restricted

/-!
# Exact token payments

A payment can spend only the immediate caller's allowance or the contract's
own funds. A token must return an ABI boolean. Fee-on-transfer, rebasing
and silent tokens are outside this interface.
-/

namespace Omegyu.Std.Settlement

open Dsl

inductive Error where
  | TransferFailed
  deriving Errors

inductive Source where
  | caller
  | contract
  deriving DecidableEq

def pay (source : Source) : Action [Address, Address, U256] Unit :=
    fun asset recipient amount => do
  let token := IERC20.Handle.mk asset
  let paid ← match source with
    | .caller => token.transferFrom caller recipient amount
    | .contract => token.transfer recipient amount
  require paid else Error.revert .TransferFailed

def collect : Action [Address, U256] Unit := fun asset amount => pay .caller asset self amount

def surface (assets : List Address) : Surface where
  methodsAllowed to value sig :=
    to ∈ assets ∧ value = 0 ∧ sig ∈ [IERC20.transferFrom.sig, IERC20.transfer.sig]

end Omegyu.Std.Settlement
