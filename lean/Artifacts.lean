import Examples.Crypto.DoubleHash
import Examples.Crypto.Verifier
import Examples.Storage.ExplicitLayout
import Examples.Access.Quorum
import Examples.Assets.Airdrop
import Examples.Assets.Escrow
import Examples.Assets.TokenReader
import Examples.Access.Delegation
import Examples.Access.ManagedLimit.Requests
import Examples.Access.ManagedToken.Proxy
import Omegyu.Std.ERC.Token.Proxy
import Examples.Upgrades.Upgradeable
import Examples.Upgrades.Release
import Examples.Assets.Wrapped
import Omegyu.Compile.Export
import Omegyu.Std.Finance.AMM.Proxy
import Omegyu.Std.ERC.Vault.Proxy
import Omegyu.Std.Finance.AMM.Factory
import Omegyu.Std.Finance.Lending.Proxy
import Tests.Curves
import Tests.Interop
import Tests.Lending
import Tests.MixedNative
import Tests.Precompile
import Tests.Stored
import Tests.Sum
import Tests.Topics
import Tests.Vault.Unlocked

/-!
# The examples' artifacts

`lake exe artifacts <directory>` compiles each example and writes
`<directory>/<Name>.json`: the ABI, the creation and runtime code, the
layout and the methods of other contracts the code calls.
`python3 scripts/gas.py` measures them on a node.
-/

open Omegyu

/-- Each artifact's file name and contract.  The vault is also written
without its lock, to measure what the lock costs. -/
def contracts : List (String × Contract) :=
  [ ("Token", Omegyu.Std.Token.contract), ("ManagedToken", Examples.ManagedToken.contract.toContract),
    ("TokenImpl", Omegyu.Std.Token.proxy ⟨"Token", "TKN", 18⟩),
    ("ManagedTokenImpl", Examples.ManagedToken.proxy.toContract),
    ("Vault", Omegyu.Std.Vault.contract.toContract), ("VaultOpen", Tests.Vault.unlocked),
    ("VaultImpl", Omegyu.Std.Vault.proxy), ("PoolImpl", Omegyu.Std.AMM.proxy),
    ("LendingImpl", Omegyu.Std.Lending.proxy),
    ("Lending", Omegyu.Std.Lending.contract.toContract),
    ("Pool", Omegyu.Std.AMM.contract.toContract),
    ("Totals", Examples.ExplicitLayout.contract),
    ("Airdrop", Examples.Airdrop.contract.toContract),
    ("Escrow", Examples.Escrow.contract.toContract),
    ("TokenReader", Examples.TokenReader.contract.toContract),
    ("Delegation", Examples.Delegation.contract.toContract),
    ("Quorum", Examples.Quorum.contract),
    ("Release", Examples.Release.contract),
    ("CounterV1", Examples.Upgradeable.first),
    ("CounterV2", Examples.Upgradeable.revision.contract),
    ("ManagedLimit", Examples.ManagedLimit.contract),
    ("ManagedLimitImpl", Examples.ManagedLimit.proxy),
    ("LimitRequests", Examples.ManagedLimit.Requests.contract),
    ("Wrapped", Examples.Wrapped.contract), ("DoubleHash", Examples.DoubleHash.contract.toContract),
    ("Verifier", Examples.Verifier.contract.toContract),
    -- Not examples: what `scripts/interop.sh` runs beside Solidity, and
    -- values with dynamic parts in storage for `python3 scripts/gas.py`.
    ("TestPrice", Tests.Lending.oracle),
    ("MixedNative", Tests.MixedNative.contract),
    ("Native", Tests.Precompile.contract), ("Curves", Tests.Curves.contract),
    ("Guestbook", Tests.Interop.guestbook), ("Sums", Tests.Sum.contract),
    ("Topics", Tests.Topics.contract), ("Stored", Tests.Stored.contract),
    ("Books", Tests.Stored.books) ]

def main (args : List String) : IO Unit := do
  let directory : System.FilePath := args.headD "artifacts"
  let rendered := contracts.map fun (name, contract) => (name, Compile.artifact contract)
  let pools := Omegyu.Std.AMM.Factory.linked.bind Compile.artifact
  let tokens := Examples.ManagedToken.Factory.linked.bind Compile.artifact
  Compile.writeArtifacts directory <|
    ("PoolFactory", pools) :: ("TokenFactory", tokens) ::
    ("ERC1967Proxy", Omegyu.Std.ERC1967Proxy.artifact) :: rendered
