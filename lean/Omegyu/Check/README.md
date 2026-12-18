# Compare concrete executions

[Check](../Check.lean) deploys the source model and the compiled
bytecode, then compares observations such as return data, revert data,
events and balances. Its network checks can also run optimized IR.
[Create3](Create3.lean) and [Reduction](Reduction.lean) support focused
checks.

Use this harness to reproduce a disagreement on a particular sequence of
calls. State the initial world, sender, value and input bytes. For a claim
over all admitted executions, use the [soundness theorems](../Compile/Law/Sound.lean)
and prove the [source law](../Logic/README.md).
