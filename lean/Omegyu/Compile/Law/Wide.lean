import Omegyu.Compile.Law.Wide.Add
import Omegyu.Compile.Law.Wide.Product
import Omegyu.Compile.Law.Wide.Shift
import Omegyu.Compile.Law.Wide.Long
import Omegyu.Compile.Law.Wide.Quotient

/-!
# Arithmetic on integers wider than a word

The code `Lower/Wide` generates for an operation on a wide integer lands
as the operation's meaning: it continues with the limbs of the result, or
panics with the code of the failure. `lower_lands` covers every `WideOp`.
Its premises: the operands' words encode their values and read only
variables bound before the code. On bound words after the initial state,
the continuation preserves fresh names (`Monotone`). Successful lowering ensures
the operation's counters fit in a word.

On copies of `maxCounter` and `lower`, subtracting two from the column
bound, omitting 256 turns of division, decreasing the maximum shift
distance by one, or accepting a counter of 2^256 broke `lower_lands`.
The unchanged copy checked.

Changes to `Lower/Wide` that these proofs reject, each made and undone on
2026-12-13:

| Family | Change | Rejected by |
|---|---|---|
| add, sub | `sum`'s second carry is `lt t s`, not `lt s t` | `sum_means`: `carry_step`, `omega` |
| compare | `less` compares `lt y x` on the leading limbs | `less_eval` |
| mul | `product`'s high word drops the borrow `lt mm lo` | `product_means` |
| div, mod | `bitwise` makes `256 * (n - 1) - 1` turns | `bitwise_continues` |
| div, mod | `bitwise` makes `256 * (n - 1) + 1` turns | `bitwise_continues`, `inv_step` |
| div, mod | `exact` makes five Newton steps, not six | `exact_means`: inverse mod `2 ^ 128` |
| quotient | `byOne` tests `high < d + 1`, not `high < d` | `byOne_lands` |
| shifts | `shift` takes `back` from 255, not 256 | `shift_means` |

Where the proof names the generated expression, the change first fails as
a mismatch; with the proof's expression changed to match, `sum_means` and
`exact_means` fail on the arithmetic, as noted.  A turn of `bitwise` has
no overflow flag: the remainder is below `2 ^ (256 * n - 1)` before each
turn (`remainder_lt`), so moved up a bit it fits.  One turn more fails
there, in `inv_step`, once the proof's count matches; with the bound in
`turn_continues` weakened to `2 ^ (256 * n)`, `omega` fails on the fit.
-/

namespace Omegyu.Compile.Wide

/-- Every operation on a wide integer lands as its meaning. -/
theorem lower_lands {k : Nat} {β γ : Ty} (op : WideOp k β γ) (x : (Ty.wide k).denote)
    (y : β.denote) {xs ys : List Ir.Expr} {use : Use} {g g' : Lowering} {code : Ir.Code}
    (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)
    (built : (lower op xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode β y)
    (mono : Monotone g use) :
    Lands use id g g' code c s m (op.eval x y) := by
  generalize hres : op.eval x y = res
  unfold lower at built
  split at built
  case isFalse => contradiction
  rename_i fits
  cases op with
  | add => exact add_lands x y c s m hres built rx ry hx hy
  | sub => exact sub_lands x y c s m hres built rx ry hx hy
  | mul =>
    exact mul_lands x y c s m hres (by simp only [maxCounter] at fits; omega) built rx ry hx hy
  | div => exact div_lands hres built rx ry hx hy mono fits
  | mod => exact mod_lands hres built rx ry hx hy mono fits
  | quotient => exact quotient_lands x y c s m hres built rx ry hx hy mono
  | wrapAdd => exact wrapAdd_lands x y c s m hres built rx ry hx hy
  | wrapSub => exact wrapSub_lands x y c s m hres built rx ry hx hy
  | wrapMul =>
    exact wrapMul_lands x y c s m hres (by simp only [maxCounter] at fits; omega)
      built rx ry hx hy
  | bitAnd => exact bitAnd_lands x y c s m hres built rx ry hx hy
  | bitOr => exact bitOr_lands x y c s m hres built rx ry hx hy
  | bitXor => exact bitXor_lands x y c s m hres built rx ry hx hy
  | shl =>
    exact shl_lands x y c s m hres built rx ry hx hy (by simp only [maxCounter] at fits; omega)
  | shr =>
    exact shr_lands x y c s m hres built rx ry hx hy (by simp only [maxCounter] at fits; omega)
  | lt => exact lt_lands x y c s m hres built rx ry hx hy
  | le => exact le_lands x y c s m hres built rx ry hx hy

end Omegyu.Compile.Wide
