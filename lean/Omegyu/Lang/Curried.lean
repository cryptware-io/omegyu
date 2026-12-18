import Omegyu.Lang.Ty

/-! # Passing decoded arguments to a Lean function in declaration order -/

namespace Omegyu

variable {α : Type}

/-- Write an invocation in the same argument order as a handler. -/
abbrev Values.Curried : List Ty → Type → Type
  | [], α => α
  | t :: ts, α => t.denote → Values.Curried ts α

def Values.apply : {ts : List Ty} → Curried ts α → Values ts → α
  | [], f, _ => f
  | _ :: _, f, (x, xs) => apply (f x) xs

end Omegyu
