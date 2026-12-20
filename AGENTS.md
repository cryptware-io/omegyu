# Develop Omegyu

Omegyu is a Lean 4 DSL, compiler, standard library and model of Prague
EVM execution. Work in this checkout. Use the root [toolchain pin](lean-toolchain)
and [Nix environments](nix/README.md).

## Start with the intended behavior

1. Answer questions with analysis. Change code when the user asks for a
   change. Check the semantics and composition before implementing it.
2. Read the relevant component README and the
   [architecture](docs/architecture.md), [style](docs/style.md) and
   [measurement](docs/performance.md) guides. Explain what an abstraction
   buys and compare alternatives on representative inputs.
3. Inspect the worktree and preserve unrelated edits. Work directly in it,
   without extra worktrees, clones or parallel copies of the repository.
4. Plan one coherent batch, including migrations, tests, module indexes,
   documentation and examples. Group related optimizations and their
   porting work before measuring the batch.

## Choose the owner

| Change | Start here |
| --- | --- |
| Syntax, types, storage or semantics | [Public modules](lean/Omegyu/README.md) |
| Reusable contract feature | [Standard library](lean/Omegyu/Std/README.md) |
| Lowering, optimization, bytecode or artifacts | [Compiler](lean/Omegyu/Compile/README.md) |
| Fork rules, execution or fees | [EVM](lean/Omegyu/Evm/README.md) |
| Application policy | [Examples](lean/Examples/README.md) |
| Regression or fixture | [Tests](lean/Tests/README.md) |
| User deployment | [Foundry project](foundry/README.md) |
| Browser editing or docs | [Website](web/README.md) |
| Distribution, checks or release | [Nix](nix/README.md) and [CI](ci/README.md) |

Keep the public package independent of examples, tests and the website.
Register public modules in `lean/Omegyu.lean` and examples in
`lean/Examples.lean`. Import laws explicitly. Place reusable code with
its owner and remove superseded paths, wrappers and duplicate compilers.

## Design the API and proof together

- Start with the most general construction the semantics support. Separate
  the shared operations and laws from choices such as the state, observation,
  environment and policy. Derive convenient defaults as specializations.
  Check the design on materially different uses before adding a special
  case. Keep one implementation and prove how each use connects to it.
- Separate contract composition, storage ownership, ABI and code placement.
  Use one structural traversal for related operations. Check how its
  evidence supports type transformations before migrating specialized APIs.
- Use dependent types and checked constructors for computable invariants.
  Accept explicit and derived evidence. For computed inputs return evidence
  or an error. Distinguish an inconclusive search from an invalid value.
  Never present unchecked data as validated.
- Specify public types and named proofs explicitly. Use well-founded
  definitions. Keep construction evidence in the data and independent
  behavior and composition laws in the owning law modules.
- State assumptions and conclusions in each theorem signature. Prove
  observable properties of installed handlers, including authorization,
  conservation and rejection before a protected effect. Check route
  inventories against dispatch so a new route breaks the proof.
- Identify methods by typed signatures and storage by projections.
  For Solidity, check the canonical input types, destination, value and
  call convention where relevant. Names alone cannot identify a method.
- Prove a property, invariant or relation that matters to a caller.
  Never copy or inline an implementation into the expected result just
  to freeze its current form. A rewrite that preserves the specified
  behavior should still satisfy the law. Use `rfl` when an independent
  specification holds by reduction. Avoid mirrored handlers, assumed
  receipts and premises that prescribe the result. Bind shared setup once.
- Link deployed word operations to mathematical specifications. State
  external trust, cryptographic binding and token accounting assumptions.
  Preserve the [axiom boundary](lean/Tests/ProofBoundary.lean). Never weaken
  proofs, bypass the kernel or introduce a trusted primitive without the
  user's decision.
- For each law, check an unchanged control and a well-typed mutation that
  should falsify it. Verify rejection at the intended proof. Restore and
  recheck the control. Record the change and rejecting proof beside the law.

## Write contracts

Keep interfaces, state, handlers and assembly separate. Put application
laws and necessary support in `<Name>/Laws.lean`. Put compiler regressions
in `lean/Tests`. Use the most general applicable library operation.

- Compose capabilities explicitly. Expose only supported methods and events
  and inspect the ABI. Contracts handling others' funds must restrict
  outgoing calls by destination and permitted surface. Apply the external
  effects frame law.
- Use checked fixed-width arithmetic. Prove that any wrapping stays in range.
  Use `Std.Math` for wide intermediates and keep unbounded arithmetic in
  specifications and proofs.
- Pass local values through returns, traversals and folds. Reserve transient
  storage for cross-frame authority. Document who sets and reads it, when
  it expires and how it is cleared.
- Justify each persistent field with a future check. Read authoritative
  state from its owner. Prefer immutables for shared constants. Compare
  direct storage with commitments. Domain-separate commitments, check
  openings on chain and emit changed members for reconstruction. Use
  Merkle proofs for independent edits or openings. Index history off chain.
- Ship one runtime per product within EIP-170. Account standards may install
  one implementation per account. Preserve source abstractions when fixing
  size regressions. Model borrowing and lending through a shared settlement.
  State authorization, cash flow, collateral and settlement obligations.

## Run bounded checks

Use a timeout on each shell command, including each command in a pipeline.
Run long jobs in the background with a log. Poll the live job and a bounded
tail. Run heavy builds, suites and forks one at a time with a hard memory
limit, for example `systemd-run --user --scope -q -p MemoryMax=48G -p MemorySwapMax=0`.
Reuse existing approvals and log paths. Bound property generators.

During development, check only affected targets and select tests by pattern.
From `lean/`, use `lake --wfail build <target>`. Run web package scripts
from `web/app/`. Keep fixtures with their tests. Exercise transaction
execution with the pinned curve library. Keep client comparisons optional.

Reserve full builds, wide suites, `lake test`, the full Prague run and
golden regeneration for explicit user requests. For requested final
verification, build with warnings as errors, check formatting, regenerate
affected goldens and review the diff. Run all affected suites on the final
commit. Rerun each affected suite after a fix.

## Review and hand off

- Measure before optimizing. Separate checking, normalization, rendering
  and asset size. Compare deep and wide inputs, successes and failures.
  Preserve sharing, types, diagnostics and kernel checks. Keep mutable
  optimizations behind pure interfaces and property-test them.
- Check website flows and layouts on desktop and mobile. Keep diagrams
  keyboard accessible and support reduced motion.
- Follow the [Google developer documentation style guide](https://developers.google.com/style).
  Update the affected guides. Check listings and links against the code.
  Keep observations, proposals and kernel-checked results distinct.
- Review the diff and run `git diff --check`. Commit each completed batch
  after its focused checks. Use explicit pathspecs for your own files.
  Follow the [contributing guide](CONTRIBUTING.md). Sign every commit and
  keep pull requests up to date with `master`. Use precise, meaningful
  commit messages that describe only the changes. Report validation in
  the handoff or pull request description.
  Push, publish, deploy or rewrite history only on explicit request.
