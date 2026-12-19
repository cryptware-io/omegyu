import Omegyu.Compile.Law.Lower.Merge
import Omegyu.Compile.Law.Lower.LiteralValues
import Omegyu.Compile.Law.Lower.CompoundExpr
import Omegyu.Logic.Total

/-!
# Conditional expressions

A conditional has the same control flow as a statement with a return
in each arm. `choose_ok` shares the statement proof, including its join.
For a Boolean operation the compiler can also evaluate both operands.
`eager_ok` relates that code to the source when the right operand always
succeeds.

Mutations checked on isolated copies of the lowering cases. Original
copies checked. The proofs rejected each of the following changes.

| Change | Rejected by |
|---|---|
| Use OR for an eager AND or AND for an eager OR | `and_ok`, `or_ok` |
| Return one for a skipped conjunction or zero for a skipped disjunction | `and_ok`, `or_ok` |
| Exchange the two branches of a conditional | `expr_ok`, at `choose_ok` |
-/

namespace Omegyu.Compile.Sim.Setting

open LowerM

variable {S : Setting} {ι : Operand}

theorem run_ite_ret {τ : Ty} (c : Expr Ty.denote .bool) (t e : Expr Ty.denote τ)
    (ctx : Context) (st : State) :
    (Stmt.ite (ι := ι) c (.ret t) (.ret e)).run ctx st =
      ((Expr.ite c t e).eval ctx).bind fun v => .ok (v, st) := by
  simp only [Stmt.run, Expr.eval]
  cases c.eval ctx with
  | error => rfl
  | ok b => cases b <;> rfl

/-- A branch on the first operand evaluates exactly the selected arm. -/
theorem choose_ok {Γ : Pairs Ty.denote Words} {τ : Ty}
    {c₁ : Expr Ty.denote .bool} {c₂ : Expr Words .bool}
    {t₁ e₁ : Expr Ty.denote τ} {t₂ e₂ : Expr Words τ}
    (okc : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' c₁ c₂)
    (okt : ∀ (S' : Setting) Γ', (∀ p ∈ Γ, p ∈ Γ') → S'.ExprOk Γ' t₁ t₂)
    (oke : ∀ (S' : Setting) Γ', (∀ p ∈ Γ, p ∈ Γ') → S'.ExprOk Γ' e₁ e₂)
    {x₁ : Expr Ty.denote τ} {x₂ : Expr Words τ} (label : String)
    (meaning : x₁.eval S.ctx = (Expr.ite c₁ t₁ e₁).eval S.ctx)
    (code : ∀ use tail, expr x₂ use tail = expr c₂ fun cs => do
      let condition ← oneWord label cs
      merge τ.size use tail fun use tail =>
        return .branch condition (← expr t₂ use tail) (← expr e₂ use tail)) :
    S.ExprOk Γ x₁ x₂ := by
  intro g use P K tail ready below ok
  rw [code, meaning]
  refine (branch_sat (ι := .unit) (tail := tail) label (Γ := Γ)
    okc (fun _ _ _ Γ' sub => ret_ok (okt _ Γ' sub) true)
    (fun _ _ _ Γ' sub => ret_ok (oke _ Γ' sub) true) Γ (fun _ m => m) ready below ok).mono
      fun code g' runs => runs.conv ?_ ?_
  · intro st hold
    refine ⟨fun b _ => by cases b <;> trivial, ?_⟩
    intro v st' hv
    rw [run_ite_ret] at hv
    cases h : (Expr.ite c₁ t₁ e₁).eval S.ctx with
    | error => rw [h] at hv; cases hv
    | ok u =>
      rw [h] at hv
      cases hv
      exact hold _ h
  · intro st _
    rw [run_ite_ret]
    cases (Expr.ite c₁ t₁ e₁).eval S.ctx <;> rfl

/-- When both operands run, use a single operation on the Boolean words. -/
theorem eager_ok {Γ : Pairs Ty.denote Words}
    {x₁ y₁ z₁ : Expr Ty.denote .bool} {x₂ y₂ z₂ : Expr Words .bool}
    (okx : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' x₁ x₂)
    (oky : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' y₁ y₂)
    (f : Bool → Bool → Bool) (op : Ir.Op2) (label : String)
    (word : ∀ a b, op.eval (Ir.ofBool a) (Ir.ofBool b) = Ir.ofBool (f a b))
    (meaning : z₁.eval S.ctx = do return f (← x₁.eval S.ctx) (← y₁.eval S.ctx))
    (code : ∀ use tail, expr z₂ use tail = expr x₂ fun xs => expr y₂ fun ys => do
      use [.bin op (← oneWord label xs) (← oneWord label ys)]) :
    S.ExprOk Γ z₁ z₂ := by
  intro g use P K tail ready below ok
  rw [code, meaning]
  refine (seq_ok okx oky ready below _ (fun a b => P (f a b)) (fun a b => K (f a b)) ?_).mono
    fun code g' runs => runs.conv ?_ ?_
  · intro Γ' g' a b xs ys mx my sub below' le
    refine Sat.bind (oneWord_sat fun x hx => Sat.bind (oneWord_sat fun y hy => ?_))
    subst hx hy
    refine ((ok.mono le).weaken sub).apply
      (Reads.bin (below'.word mx) (below'.word my)) (v := f a b)
      fun ρ m env => (rep_word rfl).mpr ⟨_, rfl, ?_⟩
    simp only [Ir.Expr.eval, env.word rfl mx, env.word rfl my, wordOf_bool, word]
  · intro st hold a ha b hb
    exact hold _ (by rw [ha, hb]; rfl)
  · intro st _
    cases x₁.eval S.ctx <;> try rfl
    cases y₁.eval S.ctx <;> rfl

theorem and_ok {Γ : Pairs Ty.denote Words}
    {x₁ y₁ : Expr Ty.denote .bool} {x₂ y₂ : Expr Words .bool}
    (okx : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' x₁ x₂)
    (oky : ∀ (S' : Setting) Γ', (∀ p ∈ Γ, p ∈ Γ') → S'.ExprOk Γ' y₁ y₂)
    (total : y₂.total = true → ∃ v, y₁.eval S.ctx = .ok v) :
    S.ExprOk Γ (.and x₁ y₁) (.and x₂ y₂) := by
  by_cases h : y₂.total = true
  · refine eager_ok okx (oky S) Bool.and .and "a conjunction"
      (fun a b => by cases a <;> cases b <;> rfl) ?_ ?_
    · obtain ⟨v, hv⟩ := total h
      simp only [Expr.eval, hv]
      cases x₁.eval S.ctx with
      | error => rfl
      | ok b => cases b <;> rfl
    · intro use tail
      simp only [expr, h, ↓reduceIte]
  · refine choose_ok okx oky (fun _ _ _ => literal_ok (τ := .bool) false)
      "a conjunction" rfl ?_
    intro use tail
    have litArm : ∀ use tail, expr (.const (τ := .bool) false) use tail = use [lit 0] :=
      fun _ _ => rfl
    rw [expr]
    simp only [h, litArm, Ty.size, Bool.false_eq_true, ↓reduceIte]

theorem or_ok {Γ : Pairs Ty.denote Words}
    {x₁ y₁ : Expr Ty.denote .bool} {x₂ y₂ : Expr Words .bool}
    (okx : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' x₁ x₂)
    (oky : ∀ (S' : Setting) Γ', (∀ p ∈ Γ, p ∈ Γ') → S'.ExprOk Γ' y₁ y₂)
    (total : y₂.total = true → ∃ v, y₁.eval S.ctx = .ok v) :
    S.ExprOk Γ (.or x₁ y₁) (.or x₂ y₂) := by
  by_cases h : y₂.total = true
  · refine eager_ok okx (oky S) Bool.or .or "a disjunction"
      (fun a b => by cases a <;> cases b <;> rfl) ?_ ?_
    · obtain ⟨v, hv⟩ := total h
      simp only [Expr.eval, hv]
      cases x₁.eval S.ctx with
      | error => rfl
      | ok b => cases b <;> rfl
    · intro use tail
      simp only [expr, h, ↓reduceIte]
  · refine choose_ok okx (fun _ _ _ => literal_ok (τ := .bool) true) oky
      "a disjunction" rfl ?_
    intro use tail
    have litArm : ∀ use tail, expr (.const (τ := .bool) true) use tail = use [lit 1] :=
      fun _ _ => rfl
    rw [expr]
    simp only [h, litArm, Ty.size, Bool.false_eq_true, ↓reduceIte]

end Omegyu.Compile.Sim.Setting
