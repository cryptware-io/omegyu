import Lean.Util.Sorry
import OmegyuNative
import Tests.Abi
import Tests.Addressable
import Tests.Assembly
import Tests.AssemblyCheck
import Tests.CompileFork
import Tests.Block
import Tests.Capability
import Tests.Combinations
import Tests.EmitCheck
import Tests.Execution.Smoke
import Tests.Creation
import Tests.Delegate
import Tests.Factory
import Tests.Create3
import Tests.Immutables
import Tests.Parts
import Tests.Deep
import Tests.Derive
import Tests.Diagnostics
import Tests.Flow
import Tests.Foundations
import Tests.ProofBoundary
import Tests.Invariant
import Tests.Protocol
import Tests.Handshake.Laws
import Tests.Gas.Analysis
import Tests.Gas.Bounds
import Tests.Gas.Capacity
import Tests.Gas.Sharing
import Tests.Gas.Build
import Tests.Gas.Network
import Tests.Gas.VaultToken
import Tests.Gas.Loops
import Tests.Gas.Native
import Tests.Gas.Optimise
import Tests.Gas.Memory
import Tests.Gas.Schedule
import Tests.Gas.Frame
import Tests.Gas.Transaction
import Tests.Gas.External
import Tests.Gas.Fork
import Tests.Heap
import Tests.Interop
import Tests.Risk
import Tests.Interest
import Tests.Inventory
import Tests.Landings
import Tests.Layout
import Tests.StorageScope
import Tests.Lowering
import Tests.List
import Tests.Literals
import Tests.Lock
import Tests.Machine
import Tests.ManagedToken
import Tests.Order
import Tests.Ownership
import Tests.Outline
import Tests.Compact
import Tests.Packing
import Tests.Packing.Records
import Tests.Bitmap
import Tests.Recursive.Laws
import Tests.Recursive.Children
import Tests.Recursive.Layers
import Tests.Recursive.Repeated
import Tests.Recursive.Mutual
import Tests.Recursive.Chains
import Tests.Recursive.Matrix
import Tests.Groth16
import Tests.Verifier
import Tests.Precompile
import Tests.ByteWord
import Tests.Encoding
import Tests.AccessManaged
import Tests.Configured
import Tests.Airdrop
import Tests.Payments
import Tests.Merkle
import Tests.Quorum
import Tests.RawCall
import Tests.Restricted
import Tests.RelativeLayout
import Tests.Signed
import Tests.Stateful
import Tests.Storage
import Tests.Stored
import Tests.Sum
import Tests.Surface
import Tests.Token
import Tests.Topics
import Tests.Transitions
import Tests.Tuple
import Tests.Lending
import Tests.Pool
import Tests.PoolFactory
import Tests.Stable
import Tests.Vault
import Tests.Wide
import Tests.Wrapped

/-!
# The test suite

`lake test` runs it and fails when a test does.
-/

-- A guarded error can still leave a named definition with a synthetic
-- sorry. Report the declaration before native initialization can run it.
open Lean in
run_cmd do
  let header := (← getEnv).header
  for mod in header.moduleNames, data in header.moduleData do
    unless mod.getRoot ∈ [`Tests, `Examples, `Omegyu, `OmegyuNative] do continue
    for decl in data.constants do
      if decl.type.hasSorry || (decl.value? (allowOpaque := true)).any (·.hasSorry) then
        throwError "Found a sorry placeholder in {decl.name} from {mod}."

def main : IO UInt32 := do
  Tests.Execution.smoke
  let failed ←
    Tests.run (Tests.Foundations.tests ++ Tests.Abi.tests ++ Tests.Layout.tests ++ Tests.StorageScope.tests
      ++ [Tests.Bitmap.scenario, Tests.Packing.scenario, Tests.Packing.nested, Tests.Packing.fixed,
        Tests.Packing.generic, Tests.Packing.Records.scenario,
        Tests.Packing.Records.pinScenario, Tests.Packing.Records.accountScenario,
        Tests.Packing.Records.flagScenario, Tests.Packing.Records.reservedScenario,
        Tests.Compact.compact, Tests.Compact.nested,
        Tests.Compact.multiword, Tests.Compact.copied, Tests.Compact.whole, Tests.Compact.mixed,
        Tests.Compact.retained,
        Tests.RelativeLayout.scenario, Tests.Lowering.DeepPayload.scenario]
      ++ [Tests.Block.scenario, Tests.Block.indexed, Tests.Landings.scenario]
      ++ Tests.Creation.tests ++ [Tests.Delegate.scenario, Tests.Factory.constructors,
        Tests.Factory.transactions, Tests.Factory.duringDeploy, Tests.Create3.scenario,
        Tests.Immutables.installations, Tests.Parts.composition, Tests.Parts.proxies]
      ++ Tests.Token.tests
      ++ Tests.ManagedToken.tests ++ [Tests.Capability.scenario] ++ [Tests.Handshake.scenario, Tests.Ownership.scenario]
      ++ Tests.Lock.tests ++ Tests.Vault.tests
      ++ [Tests.Pool.scenario, Tests.Pool.amplified, Tests.PoolFactory.scenario,
          Tests.Stable.scenario, Tests.Lending.scenario]
      ++ [Tests.Interest.rates, Tests.Interest.conversions, Tests.Risk.scenario]
      ++ Tests.Inventory.tests ++ Tests.Deep.tests ++ Tests.Flow.tests ++ Tests.Order.tests
      ++ [Tests.Payments.escrow, Tests.Payments.delegation, Tests.Restricted.scenario]
      ++ [Tests.Airdrop.scenario, Tests.Merkle.scenario, Tests.Quorum.scenario]
      ++ Tests.Wrapped.tests ++ Tests.Interop.tests ++ Tests.Assembly.tests
      ++ Tests.List.tests ++ Tests.Wide.tests ++ Tests.Signed.tests ++ Tests.Outline.tests
      ++ Tests.Tuple.tests ++ Tests.Derive.tests ++ Tests.Storage.tests ++ Tests.Surface.tests
      ++ [Tests.Recursive.scenario, Tests.Recursive.textScenario, Tests.Recursive.Children.scenario,
        Tests.Recursive.Layers.scenario, Tests.Recursive.Repeated.scenario,
        Tests.Recursive.Mutual.scenario, Tests.Recursive.Chains.scenario,
        Tests.Recursive.Matrix.scenario] ++ Tests.Sum.tests
      ++ [Tests.ByteWord.words, Tests.Encoding.scenario]
      ++ [Tests.Precompile.responses, Tests.Precompile.native,
          Tests.Groth16.scenario Omegyu.Evm.Prague.nativeOracle,
          Tests.Verifier.scenario Omegyu.Evm.Prague.nativeOracle]
      ++ [Tests.AccessManaged.scenario, Tests.AccessManaged.mixed]
      ++ Tests.RawCall.tests ++ Tests.Combinations.tests ++ Tests.Stateful.tests
      ++ Tests.Machine.tests ++ Tests.Gas.Memory.tests ++ Tests.Gas.Schedule.tests ++ Tests.Gas.Frame.tests
      ++ Tests.Gas.Bounds.tests ++ Tests.Gas.Capacity.tests ++ Tests.Gas.Loops.tests ++ Tests.Gas.Native.tests
      ++ Tests.Gas.Optimise.tests ++ Tests.Gas.Sharing.tests ++ Tests.Gas.Build.tests
      ++ Tests.Gas.Network.tests
      ++ Tests.Gas.VaultToken.tests
      ++ Tests.Gas.Transaction.tests ++ Tests.CompileFork.tests
      ++ Tests.Heap.tests
      ++ Tests.Stored.tests ++ Tests.Topics.tests ++ Tests.Literals.tests
      ++ Tests.AssemblyCheck.tests ++ Tests.EmitCheck.tests ++ Tests.Addressable.tests)
  if failed = 0 then
    IO.println "all tests passed"
    return 0
  else
    IO.println s!"{failed} tests failed"
    return 1
