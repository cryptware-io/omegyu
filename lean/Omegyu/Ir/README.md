# Intermediate representation

[Syntax](Syntax.lean) defines word operations and control flow.
[Semantics](Semantics.lean) defines what a program observes and changes.
[Pass](Pass.lean) fixes the order of constant folding, value numbering,
memory reuse, dead code removal and check fusion. The shared variant also
outlines repeated operations into procedures.

Keep a pass in [Pass](Pass) and its preservation theorem in [Law](Law).
Compose the proof in [the pass laws](Law/Pass.lean). Check both the
positive case and a case where rewriting changes the result, memory or
control flow. Compare code size and resource costs separately from
semantic agreement.
