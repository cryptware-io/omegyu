import Omegyu
import Omegyu.Check.Create3
import Omegyu.Std.Crypto.Groth16.Law
import Examples.Assets.Airdrop.Laws
import Examples.Assets.Escrow.Laws
import Examples.Assets.TokenReader.Laws
import Examples.Access.Delegation.Laws
import Examples.Crypto.DoubleHash
import Examples.Crypto.Verifier.Vectors
import Examples.Storage.ExplicitLayout
import Examples.Access.ManagedLimit.Laws
import Examples.Access.ManagedLimit.Requests
import Examples.Access.ManagedToken.Laws
import Examples.Access.ManagedToken.Proxy
import Examples.Access.Quorum.Laws
import Examples.Upgrades.Release
import Examples.Upgrades.Upgradeable
import Tests.Gas.Transaction
import Tests.Recursive
/-! Print the exact import closure for the browser compiler. -/
run_cmd do
  for name in (<- Lean.getEnv).header.moduleNames do
    IO.println s!"module:{name}"
