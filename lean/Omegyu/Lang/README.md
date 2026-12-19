# Source language

[Ty](Ty.lean), [Expr](Expr.lean) and [Stmt](Stmt.lean) describe the types,
expressions and statements that the compiler accepts. [Code](Code.lean)
binds local values. [Semantics](Semantics.lean) defines execution over a
[context and world](World.lean). [Contract](Contract.lean) installs the
constructor, receiver and callable methods.

Keep the following decisions separate.

- [Interface](Interface.lean) and [ABI](Abi.lean) describe the call boundary.
- [Placement](Placement.lean), [Layout](Layout.lean) and [Ownership](Ownership.lean)
  describe where data lives and who reserves it.
- [Policy](Policy.lean) describes which external calls are permitted.
- [Related](Related.lean) relates terms across variable representations.
- [Operand](Operand.lean) names the value that a constructor installs.
  Statements, methods and modules carry it as an index, so code reads the
  installed value at the type its contract returns and at no other.
- [Derived](Derived.lean) runs the default proofs of a contract's evidence
  in dependency order and reports a failure once, in the author's terms.

For a new operation, update evaluation, the [DSL](../Dsl/README.md),
[source laws](../Logic/README.md), [lowering](../Compile/README.md) and
the corresponding agreement proofs together.
