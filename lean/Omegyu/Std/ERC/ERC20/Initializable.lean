import Omegyu.Std.Security.Initializable
import Omegyu.Std.ERC.ERC20

/-! # Composable ERC-20 issuance

Use the same token options at direct deployment and behind a proxy.
The initial recipient is explicit. A factory or relay need not hold
any funds or authority.
-/

namespace Omegyu.Std

@[evm_simp] def ERC20.state : StoreOf ERC20.State := Store.root _

/-- A token as a part: its constructor mints the supply to a recipient.
The supply's cell names the instance. -/
def ERC20.issued (options : ERC20.Options := {}) (t : StoreOf ERC20.State := ERC20.state) :
    Part [Address, U256] Unit :=
  (ERC20.module t options).behind (ERC20.mint t) |>.once t.totalSupply

end Omegyu.Std
