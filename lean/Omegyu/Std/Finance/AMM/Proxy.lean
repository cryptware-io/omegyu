import Omegyu.Std.Finance.AMM
import Omegyu.Std.Security.Initializable.Config

/-! # AMM with per-proxy configuration -/

namespace Omegyu.Std.AMM

def config : Initializable.Config contract := { name := "Omegyu.Std.AMM.configuration" }

def plan := config.plan contract.restricted

set_option maxHeartbeats 26000000 in
def assembled := plan.module.deployed "PoolImpl" (layout := .proxy)

theorem installed : config.Installed contract.restricted assembled :=
  ⟨rfl, rfl, by restrict_calls⟩

def proxy := installed.install

def certifiedProxy := certify_contract proxy [
  .method IPool.reserveX.sig (.total 2_600) ] (fuel := 4096)

end Omegyu.Std.AMM
