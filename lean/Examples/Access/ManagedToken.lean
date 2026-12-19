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

/-- The token, its owner and its pause switch, set up together: the owner
receives the supply. The same part deploys directly and behind a proxy. -/
def token : Part [Address, U256] Unit :=
  (ERC20.issued options ++ Ownable.twoStep ++ Pausable.controlled (Ownable.onlyOwner Ownable.state))
    |>.on [Address, U256] fun admin supply => (admin, supply, admin)

def contract : RestrictedContract :=
  token.deployed "ManagedToken" |>.restrict

def limits : List Resources.Cap := [
  .method IERC20.transfer.sig (.total 49_000),
  .method IERC20.transferFrom.sig (.total 71_000) ]

def certified := certify_contract contract limits

end Examples.ManagedToken
