import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# The simp set of contract proofs

`evm_simp` collects the lemmas that turn the run of a contract's code into a
plain Lean term over the context and the state: the definitions of the
notation, the equations of the semantics and the laws of storage.
-/

/-- Lemmas that unfold contract code into what it computes. -/
register_simp_attr evm_simp
