# Code and documentation style

Use two spaces for Lean. Follow the
[Google developer documentation style guide](https://developers.google.com/style)
for comments, guides, public diagnostics and website copy. State the task
or guarantee first. Describe units, preconditions, failure behavior and
assumptions. Remove comments that repeat the next line.

## Write a contract

1. Declare the argument types and the interface. Derive `Interface` and
   use `View`, `Call` or `Payable` to identify the mutability of each method.
2. Group storage, errors and events by owner. Keep field order intentional.
   Define shared references and helpers near their first use.
3. Name the constructor `setup` and the handlers `impl`. Name each
   implementation by its role when composing interfaces, and a part by what
   it is, such as `token`.
4. Give the constructor the type `Constructor [A, B] Terms`. Its result is
   the value that deployment embeds in the runtime. Write handlers that
   read it as `IFoo.Impl.Given Terms` and read it with `immutable`.
   `deployed` accepts them only behind a constructor that returns `Terms`.
   Write handlers that read nothing as `IFoo.Impl`.
5. Assemble `contract` in one expression. Pass any receiver when deploying.
   Apply guards before `.restrict`. An `.on` override replaces the default
   permission for that method. Bind the installed value first, then the
   method parameters. See [TokenReader](../lean/Examples/Assets/TokenReader.lean).
6. Compose contracts from parts. A part is a module behind its constructor:
   `impl.module.behind setup`. `a ++ b` takes the arguments of both, runs
   each constructor and gives each module its own value. Deploy a part with
   `.deployed "Name"`, or behind proxies with `.proxied "Name"`. Use
   `.kept "namespace"` for a constructor result that belongs in per-proxy
   storage. See [ManagedToken](../lean/Examples/Access/ManagedToken.lean)
   and [how to share immutables](architecture.md#choose-what-proxies-share).
7. Put `certified` next to the contract. Specify the [domain and units](resources.md)
   of any nonconstant gas bound. Keep comparison-only deployments in tests.

The functions that assemble a contract derive their evidence as default
arguments. Pass an argument by name, such as `(layout := ...)` or
`(proof := ...)`, to supply evidence yourself. After a mistake in one
argument, Lean reports that mistake alone: the defaults that depend on it
stay quiet. A default that fails reports one error that says what is at
fault and what to change, such as the two storage roots that overlap or
the view that writes. For a new check, write that message with
[`explains` or `refuse`](../lean/Omegyu/Dsl/README.md).

Use a Lean enumeration to choose a handler before deployment. If a choice
blocks reduction, the layout, view and uniformity checks try each constructor.
Every branch must pass. [The byte-counting tests](../lean/Tests/Combinations/Matrix.lean)
combine two such parameters. Runtime inputs still use the DSL's branches.

## Use the public DSL

| Task | Preferred notation |
| --- | --- |
| Pure expression or action | `Formula [A, B] R` or `Action [A, B] R` |
| Constructor | `Constructor [A, B] Terms` |
| Method or method at a supplied store | `IFoo.f.Handler` or `IFoo.f.On State` |
| Code that reads the installed value | `IFoo.Impl.Given Terms` or `Action.Given Terms [A] R` |
| Such code at a supplied store | `IFoo.f.On.Given Terms State` or `Action.On.Given Terms State [A] R` |
| Read the installed value | `let t ← immutable` or `(← immutable).token` |
| Run code on plain ether | `(receive := Receiver.ofCode impl.deposit)` |
| Name a reusable expression | `let x := expression` |
| Evaluate once in sequence | `let x ← expression` |
| Read a field | `let q ← book.quotes[i].load` |
| Fold and keep checks only | `let _ ← policy.fold validate` |
| Encode two arguments | `ABI.encode (owner, amount)` |
| Encode a method invocation | `ABI.calldata sig (owner, amount)` |

Use ordinary comparisons, `if`, projections and return syntax. A record
is one ABI argument. Keep raw expressions, statement constructors and
continuations inside transformations that need them. Bind an action once.
Use source types for named arguments and explicit signatures for helpers.

### Sequence actions

In a contract `do` block, `balances[← next] += amount` runs `next` once.
Both `+=` and `-=` load the selected cell before running actions in the
right operand. If that operand writes the same cell, the update still
uses the original balance.

The right side of `&&` runs only when the left side is true. The right
side of `||` runs only when the left side is false. In `require ok else …`,
the contract computes the error arguments only when `ok` is false.
To run an action on both paths, bind it before the condition. See the
[evaluation order tests](../lean/Tests/Order/Actions.lean).

## Choose the storage representation

Use `Value` for computation and ABI encoding, `Storable` for packed data
with field access, and `Storage` to declare roots. Keep automatic fields
in declaration order. Use `AtSlot`, `AtBit` and `AtNamespace` when layout
is part of the interface. State any intentional gaps. Preserve the layout
when comparing two handlers that interpret the same stored state.

Use public projections in laws. Reserve physical indices and bit offsets
for [placement checks](../lean/Omegyu/Std/Storage/README.md). Specify
the range of narrowed values and whether a capacity bound counts heads,
data words or both. Access collections by logical index. Store mappings
by reference and supply the key for a lookup.

## State independent laws

Write the claim in a sentence above the theorem. Put hypotheses and
conclusions in its signature. For an installed method use
`(contract.handler API.transfer.sig).run to amount c s`. For a receiver use
`contract.receiver`. Pin the intended mutability and inventory through
`Compile.Dispatch`. State the protected effect and when it must be refused.

Keep the expected behavior independent of the implementation. For
example, state who pays, who receives the assets and how their balances
change. Copying the handler into the expected result checks its current
form and says nothing about conservation. An independent specification
can still have a proof by `rfl`.

For a [transaction invariant](architecture.md#prove-an-invariant-across-transactions),
name the property once. Put its constructor, credit and entry proofs in
an `Invariant` certificate. Use `.empty` for a constructor that leaves the
state unchanged. Use `invariant_entries` for the assembled contract so
new write methods introduce proof obligations. Keep external assumptions
separate, as in [Wrapped](../lean/Examples/Assets/Wrapped/Laws.lean).
State the balance policy explicitly if a donation could break the
property. For a wider observation, use a [transition system](../lean/Omegyu/Logic/TransitionSystem.lean).
Keep assumptions about outside activity in the step relation. Use
projections for shared state and proof-only history for past events.

When a property spans several contracts, use [registered providers](architecture.md#prove-a-property-across-registered-contracts).
State what the caller needs from each dependency. Derive it from the
installed methods when you control the implementation. Keep any remaining
trust assumptions explicit.

A method of a contract has the type `Method contract.immutables`, because
its code reads what that contract's constructor installed. Write that type
for a method variable. Write the installed type itself, such as
`Method UUPS.Self` or `Method .unit`, where a law compares methods with
code written outside the contract. Observe the installed value as
`(c.immutable Terms).token`.

A compiler rewrite must preserve the observation its context requires.
For example, a branch can observe whether a word is zero. A store can
observe every bit. Test an invalid candidate and a valid transformation.
Keep the [mutation control](proof-checks.md) beside each new law.

Use executable sources for snippets. Check every listing and diagram.
Separate proven behavior, measurements and proposals. Use sentence case
and descriptive links. Format TypeScript with the pinned Prettier and
Solidity with `forge fmt`.
