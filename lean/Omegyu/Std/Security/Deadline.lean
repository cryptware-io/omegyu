import Omegyu.Dsl.Interface

/-!
# A deadline

A call that carries a deadline, a time in seconds, fails with `Expired`
once the block's timestamp is past it.  `method` gives a method a deadline
after its own parameters; `protect` does that to every method of any
module that may write, after a check of its arguments the caller chooses,
and leaves the views as they are.  The laws are in `Deadline/Law.lean`.
-/

namespace Omegyu.Std.Deadline

open Omegyu.Dsl

/-- The deadline's error. -/
inductive Error where
  | Expired
  deriving Errors

variable {ι : Operand} {V : Ty → Type}

/-- Goes on only until the deadline. -/
def before (deadline : Expr V .u256) : Code V ι Unit := do
  require timestamp ≤ deadline else Error.revert .Expired

/-- The method with a deadline after its parameters.  A view stays one. -/
def method (m : Method ι) : Method ι := m.withParam .u256 fun _ deadline => before deadline

/-- A method that may write, checked by `check` and given a deadline after
its parameters, which the call meets before the check runs. -/
def guarded (check : (m : Method ι) → {V : Ty → Type} → Args V m.params → Code V ι Unit)
    (m : Method ι) (writes : m.mutability ≠ .view) : Method ι :=
  (m.guard (check m) fun view => absurd view writes).withParam .u256
    (fun _ deadline => before deadline) fun view => absurd view writes

/-- Every method of a module that may write, checked by `check` and given a
deadline; the views as they are.  It knows nothing of the module. -/
def protect (check : (m : Method ι) → {V : Ty → Type} → Args V m.params → Code V ι Unit)
    (M : Module ι) : Module ι :=
  M.mapMethods (Method.onWriting (guarded check))

end Omegyu.Std.Deadline
