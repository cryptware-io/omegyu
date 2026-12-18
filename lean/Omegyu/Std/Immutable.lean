import Omegyu.Lang.Contract

/-!
# Constructor values in source proofs

A call context carries the words from the executing code, which may
belong to a different account during delegation. Use the same Lean
record as the handler to supply or observe those words.
-/

namespace Omegyu

/-- Observe the constructor value as a handler reading `immutable α`
would. This observation alone does not establish which code is installed. -/
def Context.immutable (c : Context) (α : Type) {τ : Ty} [Value α τ] : α :=
  ofVal (τ.decode c.immutables)

/-- Set the immutable data for a source call. The value must have the
contract's constructor result type. This does not run the constructor. -/
def Context.withImmutable (c : Context) (C : Contract) {α : Type} {τ : Ty} [Value α τ]
    (value : α) (_result : C.ctorResult = τ := by rfl) : Context :=
  { c with immutables := τ.encode (toVal value) }

end Omegyu
