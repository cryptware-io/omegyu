import Omegyu.Compile.Law.Lower.Expr
import Omegyu.Compile.Law.Lower.Static

/-!
# Statements: values, binders and panics

`StmtOk Γ s₁ s₂ tail`: the code `stmt` makes of `s₂` runs as `s₁` does,
from a state where `Stmt.Covered` holds for the places and delegated
frames reached by `s₁`, and the continuation's precondition holds of
what it gives.  This file proves it of a value, a binder and a panic, given
it of the parts; `Merge.lean` of a condition, `Body.lean` puts the cases
together.
-/

namespace Omegyu.Compile.Sim

open LowerM

theorem sat_withLe {α : Type} {x : LowerM α} {g : Lowering} {Q : α → Lowering → Prop}
    (sat : Sat x g Q) : Sat x g fun a g' => g.Le g' ∧ Q a g' := fun a g' run => by
  obtain ⟨le, q⟩ := sat a g' run
  exact ⟨le, le, q⟩

namespace Setting

variable (S : Setting)

/-- The statement has coverage and every success satisfies `P`. -/
def Pre {ι : Operand} {τ : Ty} (s : Stmt Ty.denote ι τ) (P : τ.denote → State → Prop)
    (st : State) : Prop :=
  s.Covered (Places S.l S.used)
    (Interacts (World S.l S.used S.models) S.ctx S.c.toChildren) S.ctx st ∧
  ∀ v st', s.run S.ctx st = .ok (v, st') → P v st'

/-- The code of a statement runs as the statement does and goes on with its
value. -/
def StmtOk (Γ : Pairs Ty.denote Words) {ι : Operand} {τ : Ty} (s₁ : Stmt Ty.denote ι τ)
    (s₂ : Stmt Words ι τ) (tail : Bool) : Prop :=
  ∀ (g : Lowering) (use : Use) (P : τ.denote → State → Prop)
    (K : τ.denote → State → Except Failure (S.β × State)),
    S.Ready g → Below Γ g.nextVar → S.UseOk Γ g use P K →
      Sat (stmt s₂ use tail) g fun code g' =>
        S.Runs Γ g'.scratch code (S.Pre s₁ P) fun st =>
          (s₁.run S.ctx st).bind fun r => K r.1 r.2

variable {S} {ι : Operand}

/-- Names each word of a source variable in turn. -/
theorem namedAll_sat {σ : Ty} {v : σ.denote} {P : State → Prop}
    {R : State → Except Failure (S.β × State)} :
    (ws : List Ir.Expr) → ∀ {Γ : Pairs Ty.denote Words} {g : Lowering} {pre : List Ir.Expr}
      {use : Use}, ⟨σ, v, pre ++ ws⟩ ∈ Γ → Below Γ g.nextVar →
      (∀ ws' g₁, g.Le g₁ → Below (⟨σ, v, pre ++ ws'⟩ :: Γ) g₁.nextVar →
        Sat (use ws') g₁ fun code g₂ => S.Runs (⟨σ, v, pre ++ ws'⟩ :: Γ) g₂.scratch code P R) →
      Sat (namedAll ws use) g fun code g' => S.Runs Γ g'.scratch code P R
  | [], Γ, g, pre, use, mem, below, cont => by
    simp only [namedAll]
    refine (cont [] g (.refl g) (Below.cons (below _ mem) below)).mono fun code g' runs => ?_
    exact runs.weaken fun ρ m env => env.cons (env _ mem)
  | e :: es, Γ, g, pre, use, mem, below, cont => by
    simp only [namedAll]
    refine named_sat (post := es) mem below fun e' g₁ le₁ below₁ => ?_
    have shape : pre ++ e' :: es = (pre ++ [e']) ++ es := by simp
    refine namedAll_sat es (pre := pre ++ [e']) (by rw [← shape]; exact List.mem_cons_self)
      below₁ fun ws'' g₂ le₂ below₂ => ?_
    have shape' : pre ++ [e'] ++ ws'' = pre ++ e' :: ws'' := by simp
    rw [shape'] at below₂ ⊢
    have sub : ∀ p ∈ Γ, p ∈ (⟨σ, v, pre ++ e' :: es⟩ :: Γ) := fun _ m => List.mem_cons_of_mem _ m
    refine (cont (e' :: ws'') g₂ (le₁.trans le₂) fun p m => ?_).mono fun code g₃ runs => ?_
    · rcases List.mem_cons.mp m with rfl | m
      · exact below₂ _ List.mem_cons_self
      · exact below₂ _ (List.mem_cons_of_mem _ (sub _ m))
    · refine runs.weaken fun ρ m env p mem' => ?_
      rcases List.mem_cons.mp mem' with rfl | mem'
      · exact env _ List.mem_cons_self
      · exact env _ (List.mem_cons_of_mem _ (sub _ mem'))

/-- A value: the code of its expression. -/
theorem ret_ok {Γ' : Pairs Ty.denote Words} {τ : Ty} {e₁ : Expr Ty.denote τ}
    {e₂ : Expr Words τ} (ok : S.ExprOk Γ' e₁ e₂) (tail : Bool) :
    S.StmtOk (ι := ι) Γ' (.ret e₁) (.ret e₂) tail := by
  intro g use P K ready below cont
  simp only [stmt]
  refine (ok g use P K tail ready below cont).mono fun code g' runs => runs.conv ?_ ?_
  · intro st hold v hv
    exact hold.2 v st (by simp [Stmt.run, hv]; rfl)
  · intro st _
    simp only [Stmt.run]
    cases e₁.eval S.ctx <;> rfl

/-- A panic: the code reverts with its data. -/
theorem panic_ok {Γ : Pairs Ty.denote Words} {τ : Ty} (code : Nat) (tail : Bool) :
    S.StmtOk Γ (.panic (ι := ι) (τ := τ) code) (.panic code) tail := by
  intro g use P K _ _ _
  simp only [stmt]
  exact Sat.pure' fun _ _ _ _ _ _ _ _ _ => final_panic _ _

/-- A binder: the code of the bound statement, then, with its words named,
the code of the rest. -/
theorem bind_ok {Γ : Pairs Ty.denote Words} {σ τ : Ty} {s₁ : Stmt Ty.denote ι σ}
    {s₂ : Stmt Words ι σ} {k₁ : σ.denote → Stmt Ty.denote ι τ} {k₂ : Words σ → Stmt Words ι τ}
    {tail : Bool}
    (oks : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.StmtOk Γ' s₁ s₂ false)
    (okk : ∀ x y Γ', (∀ p ∈ (⟨σ, x, y⟩ :: Γ), p ∈ Γ') →
      S.StmtOk Γ' (k₁ x) (k₂ y) tail)
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ') :
    S.StmtOk Γ' (.bind s₁ k₁) (.bind s₂ k₂) tail := by
  intro g use P K ready below ok
  simp only [stmt]
  refine (oks Γ' sub g _ (fun v st => S.Pre (k₁ v) P st)
    (fun v st => ((k₁ v).run S.ctx st).bind fun r => K r.1 r.2) ready below ?_).mono
    fun code g' runs => runs.conv ?_ ?_
  · intro ws g₁ le₁ reads
    refine Sat.forall (someOf σ) fun v => ?_
    refine namedAll_sat ws (pre := []) List.mem_cons_self (Below.cons reads (below.mono le₁.vars))
      fun ws' g₂ le₂ below₂ => ?_
    refine okk v ws' _ (fun p mem => ?_) g₂ use P K
      (ready.mono (le₁.trans le₂)) below₂
      ((ok.mono (le₁.trans le₂)).weaken fun p mem =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub p mem))
  · intro st hold
    refine ⟨hold.1.1, fun v st' run => ⟨hold.1.2 v st' run, fun v' st'' run' => ?_⟩⟩
    exact hold.2 v' st'' (by simp only [Stmt.run, run]; exact run')
  · intro st _
    simp only [Stmt.run]
    cases s₁.run S.ctx st with
    | error => rfl
    | ok r => rfl

end Setting

end Omegyu.Compile.Sim
