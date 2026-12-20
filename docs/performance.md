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

### Measure page loads and navigation

Use a local static build with gzip compression and the site's cache and
isolation headers. Use Chromium and block the Lean archives as in the
[UI fixture](../web/app/tests/e2e/ui.ts). Run each profile five times.

| Profile | Viewport | Latency | Download | CPU slowdown |
| --- | --- | --- | --- | --- |
| Desktop | 1440 × 900 | 50 ms | 15 Mbit/s | None |
| Phone | 390 × 844 | 90 ms | 6 Mbit/s | 3× |

1. Open the homepage, **Your first contract**, Library, Playground and
   Artifacts in separate, fresh browser contexts. Record first contentful
   paint, largest contentful paint and the first frame with a CodeMirror
   editor. Check layout shifts as the editor replaces the file preview.
2. Sample encoded and decoded body sizes 400 ms after the editor mounts.
   Include the document, fonts and background requests. Prefetching can
   reduce the wait for a click while increasing downloads on a single visit.
3. From the homepage, open Docs, **Your first contract**, Library, Artifacts,
   Playground, Home and Library in order. Click links without hovering.
   Measure each click to the first frame with the destination heading and
   to the first frame with its editor. Wait 450 ms after the editor appears
   before the next click. Add the seven waits for each run and report the
   median total. Check each destination for regressions too.

Repeat the Playground check with the real Lean archives and no throttling.
Alternate the two builds on the same host. Record time to **Lean is ready**
on first load and reload, and count archive requests on each. Check Counter,
repeat with a trailing newline, replace the getter with `pure 0` and confirm
that its proof fails. Restore the source and append
`#reduce Nat.succ (List.range 100).length`. This measures a check that
includes normalization. It doesn't isolate reduction time.
