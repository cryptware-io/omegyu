import Omegyu.Std.ERC.Vault
import Omegyu.Std.Security.Initializable

/-! # Vault with per-proxy configuration

Every proxy runs the vault's code with a configuration of its own, which
its initializer stores once. `Initializable.Kept.frame` gives each method
the external surface of the vault that deploys directly.
-/

namespace Omegyu.Std.Vault

set_option maxHeartbeats 400000 in
def proxy : Contract :=
  (contract.part.kept "Omegyu.Std.Vault.configuration").proxied "VaultImpl"

def certifiedProxy := certify_contract proxy [
  .method IERC4626.previewDeposit.sig (.total 5_500) ] (fuel := 4096)

end Omegyu.Std.Vault
