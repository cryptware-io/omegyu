import Omegyu.Dsl.Budgets
import Omegyu.Std.ERC.ERC20
import Omegyu.Std.Security.Restricted

/-!
# Fixed-supply ERC-20

The constructor accepts the supply and issues it to the deployer.
The metadata is selected at assembly. The installed token has no
public supply-changing operations or external calls.
-/

namespace Omegyu.Std.Token

open Dsl

def state : StoreOf ERC20.State := Store.root _

def init : Action.On ERC20.State [U256] Unit := fun t amount => ERC20.mint t caller amount

def fixed (info : ERC20.Metadata) : Contract :=
  ((ERC20.module (ι := .unit) state { metadata := some info }).deployed "Token" (init state)
    (layout := .namespaced [(Root.of ERC20.State).decl])).restrict

def contract : Contract := fixed ⟨"Token", "TKN", 18⟩

def limits : List Resources.Cap := [
  .method IERC20.transfer.sig (.total 46_398),
  .method IERC20.transferFrom.sig (.total 68_754) ]

def certified := certify_contract contract limits

end Omegyu.Std.Token
