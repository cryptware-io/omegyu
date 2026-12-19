import Omegyu.Compile.Law.Lower.Stmt

/-!
# Join points

`merge_sat`: code two paths lead to, given a value, goes on as the
continuation does.  The paths are proved in a setting that knows what the
join point does (`Setting.withJoin`): given words of a value and a machine
that represents a state, it ends as the continuation does with them.  A
path that jumps there with the words of a value ends so (`jump_ok`).  The
scope at the jump preserves the representation of captured values
through `Retains`, including values held in memory.  `ite_ok`: a condition,
whether or not it ends the method.
-/

namespace Omegyu.Compile.Sim

open LowerM

namespace Setting

variable (S : Setting)

/-- `S` with another property of the join points and loop of the scopes
code runs in, one that asks nothing of the join points from `joins` on. -/
def rescope (scope : (Ir.Join → Ir.Target) → Ir.Target → Ir.Machine → Prop) (joins : Nat)
    (bounded : ∀ J J' N m, (∀ k < joins, J k = J' k) → scope J N m → scope J' N m) : Setting :=
  { S with scope, joins, bounded }

/-- What a join point for values of `τ` does: from words that hold a value
and a machine that represents a state where `P` holds of it, it ends as `K`
of them. -/
def Joins {τ : Ty} (P : τ.denote → State → Prop)
    (K : τ.denote → State → Except Failure (S.β × State)) (target : Ir.Target) (m : Ir.Machine) : Prop :=
  ∀ (args : List U256) (v : τ.denote) (st : State), args.length = τ.size →
    Leaves m.memory S.floor m.heap τ v args → Heap S.c S.lo m →
    World S.l S.used S.models st m → P v st →
      Final S.ok (target args m) (K v st)

/-- `S` in the scope of a join point `j` that does as `Joins P K` says. -/
def withJoin {τ : Ty} (P : τ.denote → State → Prop)
    (K : τ.denote → State → Except Failure (S.β × State)) (j : Ir.Join) (le : S.joins ≤ j) :
    Setting :=
  S.rescope (fun J N m => S.scope J N m ∧ S.Joins P K (J j) m) (j + 1) fun J J' N m agree held =>
    ⟨S.bounded J J' N m (fun k lt => agree k (by omega)) held.1, agree j (by omega) ▸ held.2⟩

variable {S} {ι : Operand}

/-- A jump to the join point with the words of a value goes on as the join
point's continuation does with the value. -/
theorem jump_ok {τ : Ty}
    {Γ : Pairs Ty.denote Words} {g : Lowering}
    {P : τ.denote → State → Prop} {K : τ.denote → State → Except Failure (S.β × State)}
    {j : Ir.Join} {le : S.joins ≤ j} :
    (S.withJoin P K j le).UseOk Γ g (fun ws => pure (.jump j ws)) P K := by
  intro ws g₁ _ _
  refine Sat.pure' fun v _ s st m env heap world pre scope => ?_
  have rep : Leaves m.memory S.floor m.heap τ v (ws.map (·.eval S.c s.vars)) :=
    env _ List.mem_cons_self
  exact (scope m Retains.refl).2 _ v st (Leaves.length τ v _ rep) rep heap world pre

/-- Code two paths lead to goes on as the continuation does with the value
each path gives, when each path does in any scope whose join points do as
the continuation does. -/
theorem merge_sat {τ : Ty} {tail : Bool}
    {Γ : Pairs Ty.denote Words}
    {g : Lowering} {use : Use} {P : τ.denote → State → Prop}
    {K : τ.denote → State → Except Failure (S.β × State)} {paths : Use → Bool → LowerM Ir.Code}
    {Q : State → Prop} {R : State → Except Failure (S.β × State)}
    (ready : S.Ready g) (below : Below Γ g.nextVar) (ok : S.UseOk Γ g use P K)
    (each : ∀ scope joins bounded g₁ use', (S.rescope scope joins bounded).Ready g₁ →
      g.Le g₁ → Below Γ g₁.nextVar → (S.rescope scope joins bounded).UseOk Γ g₁ use' P K →
      Sat (paths use' true) g₁ fun code g₂ =>
        (S.rescope scope joins bounded).Runs Γ g₂.scratch code Q R) :
    Sat (merge τ.size use tail paths) g fun code g' => S.Runs Γ g'.scratch code Q R := by
  unfold merge
  cases tail
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine Sat.bind (Sat.freshVars' τ.size ?_)
    have le₁ : g.Le { g with nextVar := g.nextVar + τ.size } :=
      ⟨Nat.le_add_right _ _, Nat.le_refl _, Nat.le_refl _, rfl⟩
    have reads : Reads (g.nextVar + τ.size) ((List.range' g.nextVar τ.size).map .var) := by
      intro e mem u free
      obtain ⟨w, inn, rfl⟩ := List.mem_map.mp mem
      simp only [Ir.Expr.free, List.mem_singleton] at free
      subst free
      exact (List.mem_range'_1.mp inn).2
    refine Sat.bind ((sat_withLe (ok _ _ le₁ reads)).mono fun body g₂ ⟨le₂, runsBody⟩ => ?_)
    refine Sat.bind (Sat.freshJoin' ?_)
    have joinsLe : S.joins ≤ g₂.nextJoin := Nat.le_trans ready.joins (le₁.trans le₂).joins
    have le₃ : g.Le { g₂ with nextJoin := g₂.nextJoin + 1 } :=
      (le₁.trans le₂).trans ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_refl _, rfl⟩
    have ready' : (S.withJoin P K g₂.nextJoin joinsLe).Ready
        { g₂ with nextJoin := g₂.nextJoin + 1 } :=
      ⟨(ready.mono le₃).1, (ready.mono le₃).2, Nat.le_refl _⟩
    refine Sat.bind ((sat_withLe (each _ _ _ _ _ ready' le₃ (below.mono le₃.vars)
      (jump_ok (le := joinsLe)))).mono
      fun scope g₄ ⟨le₄, runsScope⟩ => Sat.pure' ?_)
    intro bound s st m env heap world pre hscope
    rw [Inline.run_merged]
    simp only [Ir.Code.run]
    refine runsScope bound _ st m env heap world pre fun m' keep =>
      ⟨S.bounded _ _ _ _ (fun k lt => ?_) (hscope m' keep), ?_⟩
    · have : k ≠ g₂.nextJoin := by omega
      simp [this]
    · intro args v st' len leaves heap' world' pre'
      simp only [↓reduceIte]
      refine runsBody v (Nat.le_trans le₄.scratch bound) _ st' m' ?_ heap' world' pre' (hscope.later keep)
      refine Env.cons (rep_bind List.nodup_range' (by simpa using len) leaves)
        (keep.env (env.bind below (fun v mem => (List.mem_range'_1.mp mem).1) args))
  · simp only [↓reduceIte]
    exact each S.scope S.joins S.bounded g use ready (.refl g) below ok

/-- A condition: the code of the condition, then a branch to the code of
either statement, each going on to the continuation. -/
theorem branch_sat (label : String) {Γ : Pairs Ty.denote Words} {τ : Ty} {tail : Bool}
    {c₁ : Expr Ty.denote .bool} {c₂ : Expr Words .bool}
    {t₁ e₁ : Stmt Ty.denote ι τ} {t₂ e₂ : Stmt Words ι τ}
    (okc : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' c₁ c₂)
    (okt : ∀ scope joins bounded Γ', (∀ p ∈ Γ, p ∈ Γ') →
      (S.rescope scope joins bounded).StmtOk Γ' t₁ t₂ true)
    (oke : ∀ scope joins bounded Γ', (∀ p ∈ Γ, p ∈ Γ') →
      (S.rescope scope joins bounded).StmtOk Γ' e₁ e₂ true)
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ')
    {g : Lowering} {use : Use} {P : τ.denote → State → Prop}
    {K : τ.denote → State → Except Failure (S.β × State)}
    (ready : S.Ready g) (below : Below Γ' g.nextVar) (ok : S.UseOk Γ' g use P K) :
    Sat (expr c₂ fun cs => do
      let condition ← oneWord label cs
      merge τ.size use tail fun use tail =>
        return .branch condition (← stmt t₂ use tail) (← stmt e₂ use tail)) g fun code g' =>
      S.Runs Γ' g'.scratch code (S.Pre (.ite c₁ t₁ e₁) P) fun st =>
        ((Stmt.ite c₁ t₁ e₁).run S.ctx st).bind fun r => K r.1 r.2 := by
  refine (okc Γ' sub g _ (fun b st => if b then S.Pre t₁ P st else S.Pre e₁ P st)
    (fun b st => (if b then t₁.run S.ctx st else e₁.run S.ctx st).bind fun r => K r.1 r.2)
    false ready below ?_).mono fun code g' runs => runs.conv ?_ ?_
  · intro cs g₁ le₁ reads
    refine Sat.bind (oneWord_sat fun cond hc => ?_)
    subst hc
    refine Sat.forall false fun b => ?_
    have sub₁ : ∀ p ∈ Γ, p ∈ (⟨.bool, b, [cond]⟩ :: Γ') :=
      fun p mem => List.mem_cons_of_mem _ (sub p mem)
    have below₁ := Below.cons (v := b) reads (below.mono le₁.vars)
    have ok₁ := (ok.mono le₁).weaken (Γ' := ⟨.bool, b, [cond]⟩ :: Γ')
      fun _ mem => List.mem_cons_of_mem _ mem
    refine merge_sat (ready.mono le₁) below₁ ok₁
      fun sc n bd g₂ use' ready' _ below₂ ok' => ?_
    refine Sat.bind ((sat_withLe (okt sc n bd _ sub₁ g₂ use' P K ready' below₂
      ok')).mono fun ct g₃ ⟨le₃, runsT⟩ => ?_)
    refine Sat.bind ((sat_withLe (oke sc n bd _ sub₁ g₃ use' P K (ready'.mono le₃)
      (below₂.mono le₃.vars) (ok'.mono le₃))).mono fun ce g₄ ⟨le₄, runsE⟩ => Sat.pure' ?_)
    intro bound s st m env heap world hold scope
    have eval : cond.eval (S.rescope sc n bd).c s.vars = Ir.ofBool b := by
      rw [← wordOf_bool]; exact env.word rfl List.mem_cons_self
    simp only [Ir.Code.run, eval]
    cases b
    · exact runsE bound s st m env heap world hold scope
    · exact runsT (Nat.le_trans le₄.scratch bound) s st m env heap world hold scope
  · intro st hold b hb
    cases b
    · refine ⟨by simpa [hb] using hold.1 false hb, fun v st' run => hold.2 v st' ?_⟩
      simp only [Stmt.run, hb]; exact run
    · refine ⟨by simpa [hb] using hold.1 true hb, fun v st' run => hold.2 v st' ?_⟩
      simp only [Stmt.run, hb]; exact run
  · intro st _
    simp only [Stmt.run]
    cases c₁.eval S.ctx with
    | error => rfl
    | ok b => cases b <;> rfl

theorem ite_ok {Γ : Pairs Ty.denote Words} {τ : Ty} {tail : Bool}
    {c₁ : Expr Ty.denote .bool} {c₂ : Expr Words .bool}
    {t₁ e₁ : Stmt Ty.denote ι τ} {t₂ e₂ : Stmt Words ι τ}
    (okc : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' c₁ c₂)
    (okt : ∀ scope joins bounded Γ', (∀ p ∈ Γ, p ∈ Γ') →
      (S.rescope scope joins bounded).StmtOk Γ' t₁ t₂ true)
    (oke : ∀ scope joins bounded Γ', (∀ p ∈ Γ, p ∈ Γ') →
      (S.rescope scope joins bounded).StmtOk Γ' e₁ e₂ true)
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ') :
    S.StmtOk Γ' (.ite c₁ t₁ e₁) (.ite c₂ t₂ e₂) tail := by
  intro g use P K ready below ok
  simp only [stmt]
  exact branch_sat "a condition" okc okt oke Γ' sub ready below ok

end Setting

end Omegyu.Compile.Sim
