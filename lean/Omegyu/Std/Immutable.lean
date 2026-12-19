import Omegyu.Lang.Contract

/-!
# Constructor values in source proofs

A call context carries the words from the executing code, which may
belong to a different account during delegation. Use the same Lean
record as the handler to supply or observe those words.
-/

namespace Omegyu

/-- Observe the constructor value as a handler of a contract that installs
an `α` reads it with `immutable`. This observation alone does not establish
which code is installed. -/
def Context.immutable (c : Context) (α : Type) {τ : Ty} [Value α τ] : α :=
  ofVal (τ.decode c.immutables)

/-- The value a contract's constructor installed, as its handlers read it
with `immutable`, in the Lean type its author wrote. -/
def Contract.installed (C : Contract) (c : Context) : C.immutables.host :=
  C.immutables.read c.immutables

/-- Set the immutable data for a source call of a contract. The value has
the type the contract's constructor returns. This does not run the
constructor. -/
def Context.withImmutable (c : Context) (C : Contract) (value : C.immutables.host) : Context :=
  { c with immutables := C.immutables.write value }

end Omegyu
