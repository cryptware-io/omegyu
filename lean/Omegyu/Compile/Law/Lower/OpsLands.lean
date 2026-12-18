import Omegyu.Compile.Law.Lower.Arith
import Omegyu.Compile.Law.Wide.Basic

/-!
# From the laws of lowered arithmetic to runs

The laws of `Lower/Signed` and `Lower/Wide` say what built code does from
one scope (`Wide.Lands`): it panics as the operation's meaning fails, or
continues into the code its continuation built, with the words of the
result.  `lands_sat` turns that into `Runs` once: the continuation's code
runs for the result as a new source variable.  `Lands` says nothing of the
state of lowering on a path that panics, so `lands_sat` takes as well that
the code only grows the state (`Sat … fun _ _ => True`); `named_tame` and
`namedAll_tame` give that for naming, from continuations that grow it
(`Tame`), as every continuation a `UseOk` gives does.
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- Source variables keep their values under variables that agree below a
bound their words read below. -/
theorem Env.agree {c : Ir.Context} {Γ : Pairs Ty.denote Words} {ρ ρ' : Ir.Vars}
    {m : Ir.Machine} {lo n : Nat} (env : Env c Γ ρ m lo) (below : Below Γ n)
    (agree : ∀ v, v < n → ρ' v = ρ v) : Env c Γ ρ' m lo := by
  intro p mem
  have rep := env p mem
  unfold Rep at rep ⊢
  rwa [List.map_congr_left fun e he =>
    Ir.Expr.eval_congr c e fun v hv => agree v (below p mem e he v hv)]

/-- A continuation whose code, built from a state at or after `g` for
words that read variables named by then, only grows the state. -/
def Tame (g : Lowering) (use : Use) : Prop :=
  ∀ ws g₁, g.Le g₁ → Reads g₁.nextVar ws → Sat (use ws) g₁ fun _ _ => True

/-- `Tame` of a continuation given one word. -/
def Tame₁ (g : Lowering) (use : Ir.Expr → LowerM Ir.Code) : Prop :=
  ∀ e g₁, g.Le g₁ → Wide.Reads g₁.nextVar e → Sat (use e) g₁ fun _ _ => True

theorem Tame.mono {g g' : Lowering} {use : Use} (tame : Tame g use) (le : g.Le g') :
    Tame g' use :=
  fun ws g₁ le₁ reads => tame ws g₁ (le.trans le₁) reads

theorem Tame₁.mono {g g' : Lowering} {use : Ir.Expr → LowerM Ir.Code} (tame : Tame₁ g use)
    (le : g.Le g') : Tame₁ g' use :=
  fun e g₁ le₁ reads => tame e g₁ (le.trans le₁) reads

/-- A continuation of one word, from one of words. -/
theorem Tame.one {g : Lowering} {use : Use} (tame : Tame g use) :
    Tame₁ g fun r => use [r] := by
  intro e g₁ le reads
  refine tame [e] g₁ le ?_
  intro w mem
  rw [List.mem_singleton.mp mem]
  exact reads

/-- What makes code goes on, and then the code is made. -/
theorem Sat.then {α : Type} {x : LowerM α} {g : Lowering} {f : α → Ir.Code}
    (sat : Sat x g fun _ _ => True) : Sat (do return f (← x)) g fun _ _ => True :=
  Sat.bind (sat.mono fun _ _ _ => Sat.pure' trivial)

theorem named_tame {g : Lowering} {e : Ir.Expr} (reads : Wide.Reads g.nextVar e)
    {k : Ir.Expr → LowerM Ir.Code} (tame : Tame₁ g k) : Sat (named e k) g fun _ _ => True := by
  unfold named
  split
  · exact tame e g (.refl g) reads
  · exact Sat.bind (Sat.freshVar' (Sat.then
      (tame _ _ (le_fresh g) (Wide.Reads.var (Nat.lt_succ_self _)))))

theorem namedAll_tame : (es : List Ir.Expr) → {g : Lowering} → (∀ e ∈ es, Wide.Reads g.nextVar e) →
    {use : Use} → Tame g use → Sat (namedAll es use) g fun _ _ => True
  | [], g, _, use, tame => tame [] g (.refl g) fun _ mem => nomatch mem
  | e :: es, g, reads, use, tame => by
    unfold namedAll
    refine named_tame (reads e List.mem_cons_self) fun a g₁ le₁ ra => ?_
    refine namedAll_tame es (fun e' mem => (reads e' (.tail _ mem)).mono le₁.vars)
      fun as g₂ le₂ ras => tame _ g₂ (le₁.trans le₂) ?_
    intro w mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ra.mono le₂.vars
    · exact ras w mem

/-- Naming variables and joins also preserves the layout and scratch bound. -/
theorem _root_.Omegyu.Compile.Wide.Grows.le {g g' : Lowering} (h : Wide.Grows g g') :
    g.Le g' :=
  ⟨h.1, h.2.1, Nat.le_of_eq h.2.2.2.symm, h.2.2.1⟩

namespace Setting

variable {S : Setting}

theorem UseOk.tame {Γ : Pairs Ty.denote Words} {g : Lowering} {τ : Ty} {use : Use}
    {P : τ.denote → State → Prop} {K : τ.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) : Tame g use :=
  fun ws g₁ le reads => (ok ws g₁ le reads).mono fun _ _ _ => trivial

/-- Code that lands as an operation's meaning from every scope where the
source variables have their values, and only grows the state, runs as the
operation and then the continuation, the result a new source variable. -/
theorem lands_sat {α : Type} {Γ : Pairs Ty.denote Words} {g : Lowering} {τ : Ty}
    (static : ∀ M lo heap (v : τ.denote) ws, Leaves M lo heap τ v ws ↔ ws = τ.encode v)
    {use : Use} {P : τ.denote → State → Prop}
    {K : τ.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K)
    (below : Below Γ g.nextVar) {u : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    (same : ∀ a, u a = use (leaves a)) {x : LowerM Ir.Code} {res : Except Failure τ.denote}
    (grows : Sat x g fun _ _ => True)
    (lands : ∀ code g', x.run g = .ok (code, g') → ∀ s m, Env S.c Γ s.vars m S.floor →
      Wide.Lands u leaves g g' code S.c s m res) :
    Sat x g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, res = .ok v → P v st)
        fun st => res.bind (K · st) := by
  intro code g' built
  refine ⟨(grows code g' built).1, ?_⟩
  intro bound s st m env heap world hold scope
  have landed := lands code g' built s m env
  rcases res with failure | v
  · cases failure with
    | panic p =>
      rw [show code.run S.c s m = .reverted (Ir.panicData p) from landed]
      exact final_panic _ _
    | error e args => exact landed.elim
    | refused => exact landed.elim
  · obtain ⟨a, g₁, k, g₂, ρ, grows₁, built₁, grows₂, reads, agree, holds, runs⟩ := landed
    have sat := ok (leaves a) g₁ grows₁.le fun e he => reads e he
    rw [← same a] at sat
    obtain ⟨-, runsK⟩ := sat k g₂ built₁
    rw [runs]
    have rep : Rep S.c ρ m S.floor τ v (leaves a) := (static _ _ _ v _).mpr holds
    exact runsK v (by rw [← grows₂.2.2.2]; exact bound) { s with vars := ρ } st m
      (Env.cons rep (env.agree below agree)) heap world (hold v rfl) scope

end Setting

end Omegyu.Compile.Sim
