import Omegyu.Dsl.Deriving

/-!
# Lean's own sums as values and storage

`Option α`, `Except ε α` and `α ⊕ β` are sums of the language as an
inductive that derives `Value` is: `Option U256` is the tuple
`(uint8 tag, uint256 some)` on the wire, `none` its tag 0 with a zero.
In code, `Option.Expr α V` has `Option.Expr.none`, `Option.Expr.some x` and
`o.cases (none := …) (some := fun x => …)`.
-/

namespace Omegyu

deriving instance Storable for Option, Except, Sum

end Omegyu
