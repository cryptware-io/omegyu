import Omegyu.Lang.Related

/-!
# When an expression cannot fail

The compiler uses `total` to decide whether it may evaluate the right
operand of a short-circuit operation unconditionally. The test runs on
the compiler's variables. Its guarantee is about evaluation of the
related source expression, in any context.

Mutation checked in isolation. Classifying unsigned division as total
leaves the division case of `BinOp.eval_total` unproved. The original
classification checks.
-/

namespace Omegyu

theorem UnOp.eval_total {a b : Ty} (op : UnOp a b) (x : a.denote) (h : op.total = true) :
    ∃ v, op.eval x = .ok v := by
  cases op <;> try exact ⟨_, rfl⟩
  case complement t => cases t <;> exact ⟨_, rfl⟩
  all_goals cases h

theorem BinOp.eval_total {a b d : Ty} (op : BinOp a b d) (x : a.denote) (y : b.denote)
    (h : op.total = true) : ∃ v, op.eval x y = .ok v := by
  cases op <;> try exact ⟨_, rfl⟩
  case wide o => cases o <;> simp [BinOp.total, WideOp.total] at h <;> exact ⟨_, rfl⟩
  case signed o => cases o <;> simp [BinOp.total, SignedOp.total] at h <;> exact ⟨_, rfl⟩
  all_goals cases h

theorem Expr.Related.eval_total {V : Ty → Type} {Γ : Pairs Ty.denote V} {τ : Ty}
    {x : Expr Ty.denote τ} {y : Expr V τ} (rel : Expr.Related Γ x y) (c : Context)
    (h : y.total = true) : ∃ v, x.eval c = .ok v := by
  induction rel with
  | var | const | env => exact ⟨_, rfl⟩
  | un op _ ih =>
    simp only [Expr.total, Bool.and_eq_true] at h
    obtain ⟨u, hu⟩ := ih h.2
    simp only [Expr.eval, hu]
    exact op.eval_total u h.1
  | bin op _ _ ihx ihy =>
    simp only [Expr.total, Bool.and_eq_true] at h
    obtain ⟨u, hu⟩ := ihx h.1.2
    obtain ⟨v, hv⟩ := ihy h.2
    simp only [Expr.eval, hu, hv]
    exact op.eval_total u v h.1.1
  | cons _ _ ihx ihy | set _ _ _ ihx ihy =>
    simp only [Expr.total, Bool.and_eq_true] at h
    obtain ⟨u, hu⟩ := ihx h.1
    obtain ⟨v, hv⟩ := ihy h.2
    simp only [Expr.eval, hu, hv]
    exact ⟨_, rfl⟩
  | get _ _ ih | envHash _ _ ih =>
    obtain ⟨u, hu⟩ := ih h
    simp only [Expr.eval, hu]
    exact ⟨_, rfl⟩
  | update => cases h
  | and _ _ ihx ihy | or _ _ ihx ihy =>
    simp only [Expr.total, Bool.and_eq_true] at h
    obtain ⟨u, hu⟩ := ihx h.1
    obtain ⟨v, hv⟩ := ihy h.2
    simp only [Expr.eval, hu, hv]
    cases u <;> exact ⟨_, rfl⟩
  | ite _ _ _ ihc iht ihe =>
    simp only [Expr.total, Bool.and_eq_true] at h
    obtain ⟨b, hb⟩ := ihc h.1.1
    simp only [Expr.eval, hb]
    cases b
    · exact ihe h.2
    · exact iht h.1.2

end Omegyu
