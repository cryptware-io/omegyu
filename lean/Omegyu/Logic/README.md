# Source-level reasoning

[Handler](Handler.lean) lets a law select an installed handler through
its typed signature. Use [Result](Result.lean) for outcomes,
[Frame](Frame.lean) for unchanged state and [Policy](Policy.lean) for
the allowed calls. [Layout](Layout.lean) and [Storage](Storage.lean)
connect logical fields to storage operations.

State the intended effect independently of the implementation. For a
rejection, identify the failed condition and which effects couldn't have
occurred before it. See [the escrow laws](../../Examples/Assets/Escrow/Laws.lean).
The [compiler proofs](../Compile/README.md) connect the same source model
to emitted code.
