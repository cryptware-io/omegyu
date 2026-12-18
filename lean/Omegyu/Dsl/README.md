# Contract notation and derivation

[Notation](Notation.lean) and [Code](Code.lean) elaborate contract syntax
into [typed source terms](../Lang/README.md). [Arguments](Arguments.lean)
provides the argument conventions for handlers. [Deriving](Deriving.lean)
and [Packing](Packing.lean) turn Lean declarations into instances and
field accessors. [Budgets](Budgets.lean) handles certificate declarations.

Keep elaboration separate from execution. Return typed terms and checked
evidence from the language and library. Preserve source locations for
diagnostics and go-to-definition. Cover a change with an ordinary use,
an invalid form and a Lean expression outside contract notation.

Start with [Counter](../../../foundry/Counter.lean),
[ExplicitLayout](../../Examples/Storage/ExplicitLayout.lean) or the
[derivation tests](../../Tests/Derive.lean).
