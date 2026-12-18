import Omegyu.Std.ERC.Vault
import Omegyu.Std.Security.Initializable.Config

/-! # Vault with per-proxy configuration -/

namespace Omegyu.Std.Vault

def config : Initializable.Config contract := { name := "Omegyu.Std.Vault.configuration" }

def plan := config.plan contract.restricted

set_option maxHeartbeats 10000000 in
def assembled := plan.module.deployed "VaultImpl" (layout := .proxy)

theorem installed : config.Installed contract.restricted assembled :=
  ⟨rfl, rfl, by restrict_calls⟩

def proxy := installed.install

def certifiedProxy := certify_contract proxy [
  .method IERC4626.previewDeposit.sig (.total 5_500) ] (fuel := 4096)

end Omegyu.Std.Vault
