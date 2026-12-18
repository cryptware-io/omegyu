import Omegyu.Compile.Law.Wide.Add

/-!
# Join points and branches

`merge` gives what follows two paths a join point, which the paths jump to
with their words; where they jump to it twice or more it stays a join
point. `merge_continues` follows such code to what follows, given that each
path, built to jump, continues to the jump.

Mutation checked on copies. Lowering the readable variable bound in
`Monotone` by one excludes the last join parameter and breaks
`merge_continues`. The original copy checks.
-/

namespace Omegyu.Compile.Wide

/-- Binding variables leaves those below them alone. -/
theorem bind_below (ρ : Ir.Vars) : (vs : List Ir.Var) → (ws : List U256) → (u : Ir.Var) →
    (∀ v ∈ vs, u < v) → ρ.bind vs ws u = ρ u
  | [], _, _, _ => rfl
  | v :: vs, ws, u, h => by
    rw [Ir.Vars.bind, bind_below _ vs ws.tail u fun v' hv' => h v' (.tail _ hv')]
    simp only [Ir.Vars.set]
    rw [ite_eq_right fun e => Nat.ne_of_lt (h v (.head _)) e]

/-- Fresh variables bound to words read them back. -/
theorem bind_range' (ρ : Ir.Vars) : (a n : Nat) → (ws : List U256) → ws.length = n →
    (List.range' a n).map (fun v => ρ.bind (List.range' a n) ws v) = ws
  | _, 0, [], _ => rfl
  | a, n + 1, w :: ws, len => by
    rw [List.range'_succ, List.map_cons, Ir.Vars.bind, List.headD_cons, List.tail_cons]
    congr 1
    · rw [bind_below _ _ _ a fun v hv => (List.mem_range'_1.1 hv).1]
      simp [Ir.Vars.set]
    · exact bind_range' _ (a + 1) n ws (Nat.succ.inj len)

/-- Jumps through bindings are those of what follows them. -/
theorem jumpsTo_lets (j : Ir.Join) (bs : Bindings) (code : Ir.Code) :
    jumpsTo j (bs.foldr (fun (v, e) rest => .let_ v e rest) code) = jumpsTo j code := by
  rw [← Array.foldr_toList]
  generalize bs.toList = l
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨v, e⟩ := b
    simp only [List.foldr_cons]
    exact ih

/-- Code that continues to the end of a run continues to the end of a later
one. -/
theorem Continues.extend {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' g'' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {P : List U256 → Prop} (h : Continues use leaves g g' code c s m P) (grows : Grows g' g'') :
    Continues use leaves g g'' code c s m P := by
  obtain ⟨a, g₁, k, g₂, ρ, grows₁, built, grows₂, reads, agree, holds, runs⟩ := h
  exact ⟨a, g₁, k, g₂, ρ, grows₁, built, grows₂.trans grows, reads, agree, holds, runs⟩

/-- Code that continues from a later start continues from an earlier one,
when what it reads below the start keeps its value. -/
theorem Continues.start {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g₀ g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {P : List U256 → Prop} (h : Continues use leaves g g' code c s m P) (grows : Grows g₀ g) :
    Continues use leaves g₀ g' code c s m P := by
  obtain ⟨a, g₁, k, g₂, ρ, grows₁, built, grows₂, reads, agree, holds, runs⟩ := h
  exact ⟨a, g₁, k, g₂, ρ, grows.trans grows₁, built, grows₂, reads,
    fun v hv => agree v (Nat.lt_of_lt_of_le hv grows.1), holds, runs⟩

/-- A branch continues as the path its condition takes. -/
theorem Continues.branch {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g₁ g₂ g₃ : Lowering} {cond : Ir.Expr} {a b : Ir.Code} {c : Ir.Context} {s : Ir.Scope}
    {m : Ir.Machine} {P : List U256 → Prop} (grows₁ : Grows g g₁) (grows₂ : Grows g₁ g₂)
    (grows₃ : Grows g₂ g₃)
    (nonzero : cond.eval c s.vars ≠ 0 → Continues use leaves g₁ g₂ a c s m P)
    (zero : cond.eval c s.vars = 0 → Continues use leaves g₂ g₃ b c s m P) :
    Continues use leaves g g₃ (.branch cond a b) c s m P := by
  by_cases hc : cond.eval c s.vars = 0
  · have h := (zero hc).start (grows₁.trans grows₂)
    obtain ⟨a', g₄, k, g₅, ρ, grows₄, built, grows₅, reads, agree, holds, runs⟩ := h
    refine ⟨a', g₄, k, g₅, ρ, grows₄, built, grows₅, reads, agree, holds, ?_⟩
    show (if cond.eval c s.vars ≠ 0 then a.run c s m else b.run c s m) = _
    rw [ite_eq_right fun h => h hc]
    exact runs
  · obtain ⟨a', g₄, k, g₅, ρ, grows₄, built, grows₅, reads, agree, holds, runs⟩ :=
      ((nonzero hc).start grows₁).extend grows₃
    refine ⟨a', g₄, k, g₅, ρ, grows₄, built, grows₅, reads, agree, holds, ?_⟩
    show (if cond.eval c s.vars ≠ 0 then a.run c s m else b.run c s m) = _
    rw [ite_eq_left hc]
    exact runs

/-- A state of lowering reaches another that has named at least as many
variables and join points; scratch memory and storage roots may differ. -/
def Reaches (g g' : Lowering) : Prop := g.nextVar ≤ g'.nextVar ∧ g.nextJoin ≤ g'.nextJoin

theorem Reaches.trans {g g' g'' : Lowering} (a : Reaches g g') (b : Reaches g' g'') :
    Reaches g g'' :=
  ⟨Nat.le_trans a.1 b.1, Nat.le_trans a.2 b.2⟩

theorem Grows.reaches {g g' : Lowering} (h : Grows g g') : Reaches g g' := ⟨h.1, h.2.1⟩

/-- A continuation preserves fresh names when built after `g` on words
whose variables are already bound. Only those applications occur at
joins. The continuation may increase scratch space. -/
def Monotone (g : Lowering) (use : Use) : Prop :=
  ∀ a g₁ k g₂, Grows g g₁ → (∀ e ∈ a, Reads g₁.nextVar e) →
    (use a).run g₁ = .ok (k, g₂) → Reaches g₁ g₂

theorem Monotone.after {g g' : Lowering} {use : Use} (mono : Monotone g use)
    (growth : Grows g g') : Monotone g' use :=
  fun a g₁ k g₂ later => mono a g₁ k g₂ (growth.trans later)

/-- Code that continues to a jump that the build adds no state for grows. -/
theorem Continues.grows {j : Ir.Join} {g g' : Lowering} {code : Ir.Code} {c : Ir.Context}
    {s : Ir.Scope} {m : Ir.Machine} {P : List U256 → Prop}
    (h : Continues (fun ws => pure (.jump j ws)) id g g' code c s m P) : Grows g g' := by
  obtain ⟨a, g₁, k, g₂, ρ, grows₁, built, grows₂, -⟩ := h
  obtain ⟨-, rfl⟩ := pure_ok built
  exact grows₁.trans grows₂

/-- Code built to join continues to what follows the join point, when each
path continues to a jump with words of the join point's count, and the
paths jump at least twice, so that the join point is kept. -/
theorem merge_continues {words : Nat} {use : Use} {paths : Use → Bool → LowerM Ir.Code}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {P : List U256 → Prop} (h : (merge words use false paths).run g = .ok (code, g'))
    (mono : Monotone g use)
    (each : ∀ (j : Ir.Join) (g₁ g₂ : Lowering) (scope : Ir.Code) (J : Ir.Join → Ir.Target),
      Reaches g g₁ → (paths (fun ws => pure (.jump j ws)) true).run g₁ = .ok (scope, g₂) →
      2 ≤ jumpsTo j scope ∧ Continues (fun ws => pure (.jump j ws)) id g₁ g₂ scope c
        { s with joins := J } m (fun ws => P ws ∧ ws.length = words)) :
    Continues use id g g' code c s m P := by
  unfold merge at h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨params, g₁, hp, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := freshVars_ok words hp
  obtain ⟨body, g₂, hb, h⟩ := bind_ok h
  obtain ⟨j, g₃, hj, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := freshJoin_ok hj
  obtain ⟨scope, g₄, hs, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  have readable : ∀ e ∈ (List.range' g.nextVar words).map Ir.Expr.var,
      Reads (g.nextVar + words) e := by
    intro e mem
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 mem
    exact Reads.var (List.mem_range'_1.1 hv).2
  have grows₂ := mono _ _ _ _ (Grows.var g words) readable hb
  have grows₃ := (Grows.var g words).reaches.trans (grows₂.trans (Grows.join g₂).reaches)
  let target : Ir.Target := fun args m =>
    body.run c { s with vars := s.vars.bind (List.range' g.nextVar words) args } m
  obtain ⟨two, cont⟩ := each g₂.nextJoin _ _ scope
    (fun i => if i = g₂.nextJoin then target else s.joins i) grows₃ hs
  have grows₄ := cont.grows
  obtain ⟨a, g₅, k, g₆, ρ, -, built, -, -, -, ⟨holds, len⟩, runs⟩ := cont
  obtain ⟨rfl, rfl⟩ := pure_ok built
  rw [ite_eq_right fun h => by omega]
  refine ⟨(List.range' g.nextVar words).map .var, _, body, g₂,
    s.vars.bind (List.range' g.nextVar words) (a.map (·.eval c ρ)), Grows.var g words, hb,
    (Grows.join g₂).trans grows₄, ?_, ?_, ?_, ?_⟩
  · exact readable
  · intro v hv
    exact bind_below _ _ _ v fun u hu => Nat.lt_of_lt_of_le hv (List.mem_range'_1.1 hu).1
  · have back := bind_range' s.vars g.nextVar words (a.map (·.eval c ρ))
      (by rw [List.length_map]; simpa using len)
    have eq : ((List.range' g.nextVar words).map Ir.Expr.var).map
        (·.eval c (s.vars.bind (List.range' g.nextVar words) (a.map (·.eval c ρ)))) =
        a.map (·.eval c ρ) := by
      rw [List.map_map]
      exact back
    simp only [id]
    rw [eq]
    exact holds
  · show scope.run c { s with joins := _ } m = _
    rw [runs]
    show (if g₂.nextJoin = g₂.nextJoin then target else _) _ m = _
    rw [ite_eq_left rfl]

end Omegyu.Compile.Wide
