# Contract notation and derivation

[Notation](Notation.lean) and [Code](Code.lean) elaborate contract syntax
into [typed source terms](../Lang/README.md). [Arguments](Arguments.lean)
provides the argument conventions for handlers. [Deriving](Deriving.lean)
and [Packing](Packing.lean) turn Lean declarations into instances and
field accessors. [Budgets](Budgets.lean) handles certificate declarations.

Preserve [evaluation order](../../../docs/style.md#sequence-actions) when
adding notation. Lean lifts a nested `←` before expanding term macros.
Bind a repeated location once and keep conditional actions inside the
branch that runs them. [Action tests](../../Tests/Order/Actions.lean)
check the installed handlers and read back the compiled contract's state.

Code carries the type of the value its contract's constructor installs.
`Constructor [A] Terms` returns that value, `IFoo.Impl.Given Terms` reads it
with `immutable`, and `deployed` joins the two only when the types agree.
`Action.Given Terms [A] R` and `Action.On.Given Terms State [A] R` type the
helpers of such code. `immutable` takes no type: it has the type that the
surrounding code declares, so no other type can be read in its place.
[Parts](Parts.lean) compose modules that each install a value.

The functions that assemble a contract take their evidence as default
arguments. Each default runs its tactic under
[`derived`](../Lang/Derived.lean), which waits for the defaults its goal
depends on and stays quiet after an error that Lean has already reported.
It builds no proof itself.

A default that fails reports one error, in the author's terms. Name the
predicate and mark the function that says why it is false with
`@[explains P]`, or end the tactic with `refuse "message"`. Say what is at
fault and what to change. Never print the goal: it is evidence that the
author did not write. Where the tactic cannot decide the claim, as for a
contract that is still a variable, say that the check could not run and
name the argument that takes the evidence. Pin each message in the
[diagnostics tests](../../Tests/Diagnostics.lean).

Lean elaborates some terms late, such as a field of `a ++ b` or the braces
`{}`, and their defaults would then fail behind a notice about a parameter.
Under `open Omegyu.Dsl`, [Notation](Notation.lean) elaborates applications
through `Derived.reporting`, so that these defaults report as every other
default does. A tactic that asks whether a term fails, such as
`fail_if_success` or `first`, still gets the failure.

Keep elaboration separate from execution. Return typed terms and checked
evidence from the language and library. Preserve source locations for
diagnostics and go-to-definition. Cover a change with an ordinary use,
an invalid form and a Lean expression outside contract notation.

Start with [Counter](../../../foundry/Counter.lean),
[ExplicitLayout](../../Examples/Storage/ExplicitLayout.lean) or the
[derivation tests](../../Tests/Derive.lean).
