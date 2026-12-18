import Omegyu.Attr

/-!
# How a call ends

A call ends with a value or with a failure.  These lemmas let `simp` run a
sequence of steps through the values it knows, and turn the assumption that
a call succeeded into what must then have held at each step.
-/

namespace Omegyu.Except

variable {ε α β : Type}

@[evm_simp] theorem pure_eq (a : α) : (pure a : Except ε α) = .ok a := rfl

@[evm_simp] theorem throw_eq (e : ε) : (throw e : Except ε α) = .error e := rfl

@[evm_simp] theorem ok_bind (a : α) (f : α → Except ε β) : .ok a >>= f = f a := rfl

@[evm_simp] theorem error_bind (e : ε) (f : α → Except ε β) :
    (.error e : Except ε α) >>= f = .error e := rfl

@[evm_simp] theorem map_ok (f : α → β) (a : α) : f <$> (.ok a : Except ε α) = .ok (f a) := rfl

@[evm_simp] theorem map_error (f : α → β) (e : ε) :
    f <$> (.error e : Except ε α) = .error e := rfl

/-- A sequence succeeds when its first step does and the rest does from
that step's value. -/
@[evm_simp] theorem bind_eq_ok (x : Except ε α) (f : α → Except ε β) (b : β) :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

@[evm_simp] theorem map_eq_ok (f : α → β) (x : Except ε α) (b : β) :
    f <$> x = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]

/-- A test succeeds through the branch its condition chooses. -/
@[evm_simp] theorem ite_eq_ok (c : Prop) [Decidable c] (x y : Except ε α) (b : α) :
    (if c then x else y) = .ok b ↔ (c ∧ x = .ok b) ∨ (¬c ∧ y = .ok b) := by
  split <;> simp_all

end Omegyu.Except
