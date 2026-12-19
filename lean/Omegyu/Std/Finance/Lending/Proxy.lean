import Omegyu.Std.Finance.Lending
import Omegyu.Std.Security.Initializable

/-! # Lending with per-proxy configuration

Every proxy runs the market's code with parameters of its own, which its
initializer stores once. `Initializable.Kept.frame` gives each method the
external surface of the market that deploys directly.
-/

namespace Omegyu.Std.Lending

set_option maxHeartbeats 400000 in
def proxy : Contract :=
  (contract.part.kept "Omegyu.Std.Lending.configuration").proxied "LendingImpl"

def certifiedProxy := certify_contract proxy [
  .method IMarket.borrowRate.sig (.total 14_380) ] (fuel := 4096)

end Omegyu.Std.Lending
