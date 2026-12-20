# Choose a resource guarantee

Prague gas depends on the input, starting world, warm accesses, refunds
and child executions. A certificate bounds execution for the stated
domain. A receipt gives the charge for one supplied transaction. Stack
and memory peaks count words in the specified frame.

## Pick a declaration

| Need | Declaration | Example |
| --- | --- | --- |
| Uniform ceiling including bounded children | `.total` | [Wrapped](../lean/Examples/Assets/Wrapped.lean) |
| Local cost plus unknown child spending | `.plusCalls` | [Call analysis](../lean/Omegyu/Compile/Resources/Prague.lean) |
| Cost that depends on return or revert data | `.replies` | [TokenReader](../lean/Examples/Assets/TokenReader.lean) |
| Bound with a memory term | `.memory` | [ManagedLimit](../lean/Examples/Access/ManagedLimit.lean) |
| Argument-dependent limits on a bounded domain | `.limits` | [DoubleHash](../lean/Examples/Crypto/DoubleHash.lean) |
| Selected deployment and call scenarios | `.cases` | [Case checks](../lean/Omegyu/Compile/Resources/Cases.lean) |

Use `certify_contract` for a checked build with uniform limits. It infers
limits for unlisted routes. Use `certify_equations` to freeze selected
method equations. A row names a typed signature. An unlisted method in
an equation list acquires no user-specified ceiling.

Use [`#gas_equation`](../lean/Omegyu/Dsl/Budgets.lean) to inspect coefficients
before choosing a bound. For sizes, `.exact n` fixes the size and
`.between lo hi` includes both endpoints. See the
[multiple argument tests](../lean/Tests/Gas/Loops.lean). A limit on input
size is a premise of the certificate. Add a runtime check if the contract
must enforce it for callers.

## Read the result

[Compile.gas_equation](../lean/Omegyu/Compile/Resources/Equation.lean)
provides a forecast and a fee equation for a successful Prague compilation.
When static analysis is inconclusive, the forecast can use the transaction
grant as a spending limit. That result gives no guarantee that the grant
is sufficient. A failed search for a uniform bound leaves the claim open.

For the [double hash](../lean/Examples/Crypto/DoubleHash.lean), the first
SHA-256 input varies and the second is always 32 bytes. The certificate
covers up to 80 input bytes. The method itself accepts longer messages.
For the [Groth16 verifier](../lean/Examples/Crypto/Verifier.lean), the arity
is fixed. Its 229,710 gas ceiling includes the two BLS12-381 multi-scalar
multiplications and a four-pair check. Both examples use the
[Prague precompile schedule](../lean/Omegyu/Evm/Prague/Precompile/Prices.lean).
A failed precompile can consume its entire grant.

## Account for external calls

- [Wrapped](../lean/Examples/Assets/Wrapped.lean) caps the recipient's
  grant at 20,000 gas including the value stipend. That bounds spending.
  A recipient can still fail.
- [Escrow](../lean/Examples/Assets/Escrow.lean) bounds local work as a
  function of reply words. Account for memory expansion and the token's
  execution separately. A successful one-word ABI response does not limit
  the length of a revert.
- [Vault](../lean/Omegyu/Std/ERC/Vault/Law/Resources.lean) links a symbolic
  asset address to a certified token. Applying the combined bound requires
  the deployed implementation, call convention and funding premises. A
  deeper unknown child stays in the equation until it is bounded.
  The [same registration](architecture.md#prove-a-property-across-registered-contracts)
  supplies the proof of exact transfers. For a third caller, use
  `(p.method apart IERC4626.deposit.sig).dependency`, where `p` is
  the vault pricing result and `apart` proves that the vault and token
  addresses differ. The [linked transaction checks](../lean/Tests/Gas/VaultToken.lean)
  give a Prague execution ceiling of 146,052 gas for a deposit and
  151,481 for the test client that calls it. Both exclude intrinsic gas.
- A proxy implementation and its [ERC-1967 forwarder](../lean/Omegyu/Std/ERC/ERC1967Proxy.lean)
  execute different code. Include the forwarding frame when budgeting the
  transaction. A certificate for the implementation alone omits that cost.

## Relate the bound to a transaction

The [inspector](../lean/Omegyu/Compile/Resources/Build.lean) analyzes
emitted bytecode. The [capacity check](../lean/Omegyu/Compile/Resources/Capacity/Check.lean)
addresses lowered allocation requests, including checks that can fail
before the EVM expands memory. [Funded execution](../lean/Omegyu/Compile/Law/Sound/History.lean)
requires the applicable limits, sufficient gas and the external premises.

[Transaction settlement](../lean/Omegyu/Evm/Gas/Transaction/Law.lean)
accounts for intrinsic gas, frame charges, the refund cap and the calldata
floor. Blob fees are separate. Inspect [a concrete bill](../lean/scripts/ProveGas.lean)
or use the [measurement guide](performance.md) for a comparison.
