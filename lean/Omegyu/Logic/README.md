# Source-level reasoning

[Handler](Handler.lean) lets a law select an installed handler through
its typed signature. Use [Result](Result.lean) for outcomes,
[Frame](Frame.lean) for unchanged state and [Policy](Policy.lean) for
the allowed calls. [Layout](Layout.lean) and [Storage](Storage.lean)
connect logical fields to storage operations. [Given](Given.lean) says
what code does where another value is installed, and [Parts](Parts.lean)
what the constructor and the methods of several parts do side by side.

Use [TransitionSystem](TransitionSystem.lean) to prove a property over
finite runs. Combine observations of a shared state with `sync` and
accumulate proof-only history with `track`. See the
[installed system](../Compile/Law/Sound/Transitions.lean) for the link
to Prague execution.

For one account, use [Invariant](Invariant.lean) to check the constructor and every
installed entry against a property of persistent fields, immutable words
and ether. The default policy admits extra ether.
[Deployment and history](../Compile/Law/Sound/Invariant.lean)
carry that property across settled transactions.

For several accounts, use `Stores.Preserves` to relate persistent
fields before and after each handler. The [network proof](../Compile/Law/Sound/Protocol.lean)
carries these fields through nested calls and rollbacks.

State the intended effect independently of the implementation. For a
rejection, identify the failed condition and which effects couldn't have
occurred before it. See [the escrow laws](../../Examples/Assets/Escrow/Laws.lean).
The [compiler proofs](../Compile/README.md) connect the same source model
to emitted code.
