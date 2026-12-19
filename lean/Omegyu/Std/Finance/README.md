# Finance components

[Covers](Covers.lean) bounds the sum of all claims by the available
reserve. Use `Covers.update` when one holder deposits or withdraws.

[Shares](Shares.lean) defines conversion and rounding. [Interest](Interest.lean)
provides rate models including [a utilization kink](Interest/Kink.lean).
[Lending](Lending.lean) and [Settlement](Settlement.lean) describe loan
and payment obligations. State the token and accounting assumptions when
using them in a handler law.

[AMM](AMM.lean) supports constant-product and amplified pools. The
[amplified invariant](AMM/Stable/Theory.lean) uses token base units.
For positive depth `D`, reserves `x` and `y`, and `n = 4A`, it requires
`D³ + 4xy(n − 1)D ≤ 4xyn(x + y)`. The
[solver](AMM/Stable/Solver.lean) and [laws](AMM/Stable/Law.lean)
specify the integer calculation. Check rounding, zero liquidity and the
largest permitted output when changing a curve. Use the
[pool](../../../Tests/Pool.lean) and [stable swap](../../../Tests/Stable.lean)
tests for concrete examples.
