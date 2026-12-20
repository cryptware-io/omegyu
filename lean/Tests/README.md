# Regression tests

Build a single module with `just build Tests.Export`. This runs its Lean
declarations, including any examples and evaluation checks. For tests that
use a linked executable, inspect [Main.lean](Main.lean) for registration.
The [native import](../native/README.md) supplies the curve provider.

| Area | Representative checks |
| --- | --- |
| Public DSL | [Derivation](Derive.lean), [installed values](Immutables.lean), [contracts of several parts](Parts.lean), [diagnostics](Diagnostics.lean), [storage packing](Packing.lean), [recursion](Recursive.lean) |
| Compilation | [Lowering](Lowering.lean), [emission](EmitCheck.lean), [assembly](AssemblyCheck.lean), [artifacts](Export.lean) |
| Combined DSL features | [Static and delegated calls, deployment, nested values and rollback](Combinations.lean), [ordered pairs of operations](Combinations/Matrix.lean), [live vectors across calls](Combinations/Pressure.lean) |
| Contract behavior | [Wrapped](Wrapped.lean), [vault](Vault.lean), [handshakes](Handshake.lean) |
| Transaction invariants | [Wrapped solvency and rejected extensions](Invariant.lean), [balance policies, shared worlds and history](Transitions.lean), [registered providers](Protocol.lean) |
| Execution | [Machine](Machine.lean), [precompiles](Precompile.lean), [Prague fixtures](Execution/README.md) |
| Guarantees | [Proof dependencies](ProofBoundary.lean), [gas bounds](Gas/Bounds.lean), [end-to-end checks](EndToEnd.lean) |

Keep the invalid case beside the accepted case. Assert observable behavior
or the expected diagnostic. A passing comparison covers its inputs.
Prove general claims in the library or in the contract's laws.

The [combination tests](Combinations.lean) run with and without code
sharing. [`step`](Combinations/Harness.lean) compares the source, optimized
IR and bytecode with the same Prague execution budget, then checks a
complete transaction. Set `gasSensitive := true` when a test depends on
[child gas exhaustion](Combinations/Calls.lean). This skips the extra
unmetered comparison. See the [coverage assumptions](../../docs/architecture.md#read-the-main-theorems)
for registered static calls. The [frame tests](Combinations/Frames.lean)
compare successful reads, explicit reverts and prohibited effects through
ordinary and delegated calls.

Use an anonymous `example` under `#guard_msgs` for a term that should fail.
Lean can keep a failed named definition with a `sorry` placeholder even
when the diagnostic matches. When testing a deriving handler, discard the
declarations with `withoutModifyingEnv` as in [Diagnostics](Diagnostics.lean).
[The test runner](Main.lean) checks imported project declarations for
placeholders before linking.

`just test` runs the regression driver. The [Prague corpus](../testdata/ethereum/README.md)
has a separate runner. Both full runs are part of [CI](../../ci/README.md).
