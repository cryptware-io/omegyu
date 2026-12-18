import Omegyu.Dsl.Budgets
import Omegyu.Std.ERC.ERC20.Initializable
import Omegyu.Std.Security.Ownable.Initializable
import Omegyu.Std.Security.Restricted
import Omegyu.Std.Security.Pausable.Initializable

/-!
# A managed token

The owner can mint and pause transfers. The same pause guard applies to
both direct and delegated transfers. The initial owner receives the
entire initial supply.
-/

namespace Examples.ManagedToken

open Omegyu Omegyu.Dsl Omegyu.Std

/-- Tokens do not move while the contract is paused. -/
def hooks : ERC20.Hooks where
  beforeTransfer _ _ _ := Pausable.whenNotPaused Pausable.state

def options : ERC20.Options where
  hooks
  metadata := some ⟨"Managed Token", "MGT", 18⟩
  mint := some (.owner Ownable.state)

def plan : Initializable.Plan [Address, U256] where
  parts := [
    ERC20.issued options,
    Ownable.twoStep.on fun admin _ => admin,
    Pausable.controlled (Ownable.onlyOwner Ownable.state) ]

def contract : RestrictedContract :=
  plan.api.deployed "ManagedToken" plan.constructor
    |>.restrict

def limits : List Resources.Cap := [
  .method IERC20.transfer.sig (.total 49_000),
  .method IERC20.transferFrom.sig (.total 71_000) ]

def certified := certify_contract contract limits

end Examples.ManagedToken
