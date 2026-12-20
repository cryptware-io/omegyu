# Measure a change

Start with the user operation that regressed. Fix the toolchain, CPU
allocation, worker count, memory limit, compiler options, inputs and
initial state. Record cold and warm runs separately. Compare the same
observations before and after the change.

## Lean checking

- Time elaboration, normalization, kernel checking and diagnostic printing
  separately. A fast executable does not imply a cheap proof.
- Use `LEAN_NUM_THREADS=1` for isolated comparisons. When comparing
  declarations, disable asynchronous elaboration in the probe and sample
  `IO.getNumHeartbeats` around the same declarations. Report the raw
  counter and wall time with their units.
- Compare shallow, deep and wide inputs. Include successes and rejections.
  Preserve sharing and avoid repeating derivation or validation work.
  Keep internal types explicit where inference repeats the same search.
- For resource changes compare [Wrapped's kernel check](../lean/Tests/Gas/WrappedImage.lean),
  [shared paths](../lean/Tests/Gas/Sharing.lean), [variable arguments](../lean/Tests/Gas/Loops.lean)
  and [the deployment check](../lean/scripts/ProveBounds.lean) as applicable.
  Keep evidence on literal bytes separate from the check that compilation
  produced those bytes.

## Compiler and storage

Use [CheckCost](../lean/CheckCost.lean) to isolate sharing, emission,
assembly and decoding costs. For an optimization compare the same contract
and target with the pass enabled and disabled. Preserve diagnostic behavior
and the acceptance boundary of each validator.

Count creation and installed bytes separately. Include immutable words in
the installed size. Report storage words reserved, words actually written,
creation gas, first use and repeat use. Compare packed updates in isolation
and in batches. Check a first append, another element in the same word
and the first element of the next word. Exercise deep paths and wide groups
separately for recursive layouts.

## EVM execution

When changing [`World.oracle`](../lean/Omegyu/Lang/World.lean), compare a
single `hasCode` lookup at depths 10, 18 and 1,024. Then run the
[frame tests](../lean/Tests/Combinations/Frames.lean). Construct child
oracles inside each callback. Preparing both static and ordinary children
ahead of time doubles the work at each depth.

Specify the fork, transaction, block, access list, initial world, child
implementations and grant limits. Record gross execution, intrinsic gas,
refund and final charge separately. State whether a bound covers other
frames. For external responses, exercise successful and reverting data
of several lengths. For precompiles include invalid inputs and insufficient
grants.

The [Solidity comparison](../lean/Examples/Solidity/README.md) pins the
compiler settings and replays transactions in two models. A measured
receipt is evidence about that input. Link a universal claim to the
[corresponding theorem](resources.md).

## Website

Time `npm run content` in `web/app` separately from prerendering and the
browser tests. Record the worker count, stage timings and cache hits.
Stages overlap, so measure total elapsed time independently. Compare a
cold build, an unchanged rebuild and an edit to a shared import. Check
the published hover data, contract artifacts, transaction traces and
browser import list on each run. See [the build cache](../web/docs/ARCHITECTURE.md#rebuild-after-a-change).

For [browser tests](../web/docs/ARCHITECTURE.md#run-browser-tests),
compare the same test names and engines. Measure elapsed time and peak
memory with the runner's CPU and memory limits. Use `--workers 1` to
isolate compiler reuse, then check concurrent UI and compiler work with
the default limits. Keep cold startup tests in fresh browser contexts.

Measure first navigation, cache reuse, compiler startup, first and repeat
checks, normalization, and rendering independently. Report transferred and
unpacked bytes separately. Use the same browser, viewport and published
module. Include a failing proof and a working one. Check keyboard navigation,
reduced motion and layout on mobile and desktop. See the
[site architecture](../web/docs/ARCHITECTURE.md).
