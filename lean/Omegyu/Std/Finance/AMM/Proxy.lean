import Omegyu.Std.Finance.AMM
import Omegyu.Std.Security.Initializable

/-! # AMM with per-proxy configuration

Every proxy runs the pool's code with a pair of its own, which its
initializer stores once. `Initializable.Kept.frame` gives each method the
external surface of the pool that deploys directly.
-/

namespace Omegyu.Std.AMM

set_option maxHeartbeats 400000 in
def proxy : Contract :=
  (contract.part.kept "Omegyu.Std.AMM.configuration").proxied "PoolImpl"

def certifiedProxy := certify_contract proxy [
  .method IPool.reserveX.sig (.total 2_600) ] (fuel := 4096)

end Omegyu.Std.AMM
