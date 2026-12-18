import Omegyu.Compile.Law.Signed.Op
import Omegyu.Compile.Law.Signed.Unary
import Omegyu.Compile.Law.Signed.Cast
import Omegyu.Compile.Law.Signed.Fit

/-!
# Signed arithmetic and integer conversions

The code `Lower/Signed` generates lands as the meaning of its operation:
the value, given on to the code that uses it, or the panic of the failure.
`binOp_lands` covers every `SignedOp`, `neg_lands` negation, and
`complement_lands`, `cast_lands` and `fit_lands` complements and
conversions between every pair of integer types.  Each takes operands whose
words encode their values and read only variables bound before the code.

Replayed on 2026-12-14 with passing controls. In `add_word_lands` the
construction of the overflow test is checked separately so the wrong sign
fails at the comparison without unfolding the lowering monad.

| Change | Rejected by |
|---|---|
| A 256-bit sum wraps where `y` is positive (`sgt y 0`), not negative | `add_word_lands` |
| `cast` keeps the word of `uint n` as `int m` for `n ≤ m`, not `n < m` | `cast_lands` |
| `fit` skips the test from `uint n` to `int m` for `n ≤ m`, not `n < m` | `fit_lands` |
-/
