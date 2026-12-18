import Omegyu.Std.Finance.Lending
import Omegyu.Std.Security.Initializable.Config

/-! # Lending with per-proxy configuration -/

namespace Omegyu.Std.Lending

def config : Initializable.Config contract := { name := "Omegyu.Std.Lending.configuration" }

def plan := config.plan contract.restricted

set_option maxHeartbeats 26000000 in
def assembled := plan.module.deployed "LendingImpl" (layout := .proxy)

theorem installed : config.Installed contract.restricted assembled :=
  ⟨rfl, rfl, by restrict_calls⟩

def proxy := installed.install

def certifiedProxy := certify_contract proxy [
  .method IMarket.borrowRate.sig (.total 14_380) ] (fuel := 4096)

end Omegyu.Std.Lending
