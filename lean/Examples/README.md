# Example contracts

Start with a contract, then read its installed handler laws. The
[example index](../Examples.lean) lists the modules that the development
package imports together. The [artifact exporter](../Artifacts.lean)
selects deployments to serialize.

| Learn how to | Read |
| --- | --- |
| Define the ABI and constructor | [Standalone counter](../../foundry/Counter.lean) |
| Mix explicit and automatic fields | [Storage layout](Storage/ExplicitLayout.lean) |
| Restrict methods and manage roles | [Managed limit](Access/ManagedLimit.lean) and [laws](Access/ManagedLimit/Laws.lean) |
| Fold over recursive data | [Quorum](Access/Quorum.lean) |
| Limit the gas sent with ether | [Wrapped asset](Assets/Wrapped.lean) |
| Prove that ether covers all holders' claims | [Wrapped solvency](Assets/Wrapped/Laws.lean) and [transaction history](../Tests/Invariant.lean) |
| Constrain calls to another token | [Escrow](Assets/Escrow.lean) and [laws](Assets/Escrow/Laws.lean) |
| Verify a Merkle claim | [Airdrop](Assets/Airdrop.lean) |
| Configure an immutable verification key | [Groth16 verifier](Crypto/Verifier.lean) and [vectors](Crypto/Verifier/Vectors.lean) |
| Initialize a proxy and change implementation | [Upgradeable counter](Upgrades/Upgradeable.lean) and [Forge scripts](../../foundry/script/Deploy.s.sol) |

Keep reusable implementations in [Std](../Omegyu/Std/README.md).
For a new example, follow the [contract conventions](../../docs/style.md),
register the module and check its laws with `just build Examples.<path>.Laws`.
Document assumptions about callers, external contracts and time. Put
compiler regressions in [Tests](../Tests/README.md). Use the
[Solidity comparisons](Solidity/README.md) to study measured costs.
