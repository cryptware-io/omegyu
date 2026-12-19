import Omegyu.Compile.Law.Lower.Topic

/-!
# Events

`emits_ok` proves the log contains the event signature, its indexed
topics in order, and the ABI encoding of the remaining arguments.

Mutations rejected in isolated copies of `topics`.
The unchanged copies pass. Reading the log data from zero in a copy
of the statement compiler broke `emits_ok`. The control checked.

| Change | Rejected by |
|---|---|
| Drop an unindexed argument | `topics_sat` |
| the topics of indexed arguments in reverse order (`ts ++ [w]`) | `topics_sat` |
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- Each argument with its type and whether it is indexed, as `stmt`
flags the arguments of an event. -/
def flag : List Bool → List Ty → List (List Ir.Expr) → List (Bool × Ty × List Ir.Expr)
  | flags, τ :: τs, ws :: each => (flags.headD false, τ, ws) :: flag flags.tail τs each
  | _, _, _ => []

theorem zipIdx_flag (flags : List Bool) :
    (k : Nat) → (τs : List Ty) → (each : List (List Ir.Expr)) →
      ((τs.zip each).zipIdx k).map (fun x => (flags.getD x.snd false, x.1.fst, x.1.snd)) =
        flag (flags.drop k) τs each
  | k, τ :: τs, ws :: each => by
    rw [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, zipIdx_flag flags (k + 1) τs each]
    simp only [flag, List.tail_drop, List.headD_eq_head?_getD, List.head?_drop,
      List.getD_eq_getElem?_getD]
  | _, [], _ => by simp [flag]
  | _, _ :: _, [] => by simp [flag]

/-- The topics evaluate to the indexed words in order. All other
arguments keep their original values and representations. -/
theorem Setting.topics_sat {S : Setting} {P : State → Prop}
    {R : State → Except Failure (S.β × State)} {Γ : Pairs Ty.denote Words}
    {g : Lowering} {τs : List Ty} {each : List (List Ir.Expr)} {vs : Values τs}
    {use : List Ir.Expr → List (Ty × List Ir.Expr) → LowerM Ir.Code} {flags : List Bool}
    (held : Each Γ τs each vs)
    (below : Below Γ g.nextVar)
    (cont : ∀ Γ' g₁ (ts : List Ir.Expr) (data : List (Ty × List Ir.Expr))
      (args : Values (data.map Prod.fst)), (∀ q ∈ Γ, q ∈ Γ') → g.Le g₁ → Below Γ' g₁.nextVar →
      Each Γ' (data.map Prod.fst) (data.map Prod.snd) args →
      Emitted.unindexed τs flags vs = ⟨_, args⟩ →
      (∀ ρ m, Env S.c Γ' ρ m S.floor → ts.map (·.eval S.c ρ) = Emitted.indexed τs flags vs) →
      Sat (use ts data) g₁ fun code g₂ => S.Runs Γ' g₂.scratch code P R) :
    Sat (topics (flag flags τs each) use) g fun code g' => S.Runs Γ g'.scratch code P R := by
  induction τs generalizing Γ g each use flags with
  | nil =>
    cases held
    exact cont Γ g [] [] () (fun _ h => h) (.refl g) below .nil rfl (fun _ _ _ => rfl)
  | cons τ τs ih =>
    cases held with
    | @cons _ _ v ws each vs mem rest =>
      simp only [flag]
      cases on : flags.headD false
      · simp only [topics]
        refine ih rest below ?_
        intro Γ₁ g₁ ts data args sub le below₁ kept plain eval
        refine cont Γ₁ g₁ ts ((τ, ws) :: data) (v, args) sub le below₁
          (.cons (sub _ mem) kept) ?_ ?_
        · simp only [Emitted.unindexed, on, Bool.false_eq_true, ↓reduceIte]
          rw [plain]
          rfl
        · intro ρ m env
          simp only [Emitted.indexed, on, Bool.false_eq_true, ↓reduceIte, List.nil_append, eval ρ m env]
      · simp only [topics]
        refine Setting.topic_ok (S := S) mem g _ P R below ?_
        intro Γ₁ e g₁ sub le below₁ head
        refine ih (Each.mono sub rest) below₁ ?_
        intro Γ₂ g₂ ts data args sub' le' below₂ kept plain eval
        refine cont Γ₂ g₂ (e :: ts) data args (fun q h => sub' q (sub q h)) (le.trans le')
          below₂ kept ?_ ?_
        · simp only [Emitted.unindexed, on, ↓reduceIte, plain]
        · intro ρ m env
          simp only [Emitted.indexed, on, ↓reduceIte, List.map_cons, eval ρ m env]
          rw [← head ρ m (env.mono sub')]
          rfl

/-- A machine that adds an event's log to one that represents a state
represents the state with the event. -/
theorem World.log {l : Layout} {used : Slot.Footprint} {st : State} {m m' : Ir.Machine}
    {owner : Address} {R : Models owner}
    (world : World l used R st m) (storage : m'.storage = m.storage)
    (transient : m'.transient = m.transient) (balance : m'.balance = m.balance)
    (others : m'.world = m.world) (E : Emitted) (logs : m'.logs = ⟨E.topics, E.data⟩ :: m.logs) :
    World l used R (st.log E) m' := by
  have kept : Kept l used st m' :=
    (world.machine (m' := {m' with logs := m.logs}) storage transient balance others rfl).kept
  exact ⟨kept, world.canonical, balance.trans world.balance, (by rw [others]; exact world.others),
    (by rw [logs, world.logs]; rfl), by rw [others]; exact world.nonce⟩

namespace Setting

variable {S : Setting} {ι : Operand}

/-- The code of an event logs it. -/
theorem emits_ok :
  ∀ {Γ : Pairs Ty.denote Words} (e : EventDecl) {xs₁ : Args Ty.denote e.params}
    {xs₂ : Args Words e.params}, Args.Related Γ xs₁ xs₂ →
    ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → ∀ tail,
      S.StmtOk (ι := ι) Γ' (.emit e xs₁) (.emit e xs₂) tail := by
  intro Γ e xs₁ xs₂ rel Γ' sub tail g use P K ready below ok
  simp only [stmt]
  refine (args_sat rel Γ' sub g _
    (fun vs st => P () (st.log ⟨e, vs⟩))
    (fun vs st => K () (st.log ⟨e, vs⟩)) ready below ?_).mono
    fun code g' runs => runs.conv ?_ ?_
  · intro Γ'' each vs g₁ sub' le₁ below₁ each'
    rw [zipIdx_flag e.indexed 0 e.params each, List.drop_zero]
    refine topics_sat each' below₁ ?_
    intro Γ₂ g' ts data args sub₂ le below₂ kept plain topics
    refine Sat.ite' (fun _ => Sat.throw') fun _ => ?_
    refine encoded_sat kept below₂ ?_
    intro offset size g₂ le₂ _ _
    refine Sat.bind ((ok [] g₂ (le₁.trans (le.trans le₂)) (fun _ m => by cases m)).mono
      fun code g₃ runs => Sat.pure' ?_)
    rintro bound s st m env heap world hold scope ⟨miss, bytes⟩
    simp only [Ir.Code.run, miss, Bool.false_eq_true, ↓reduceIte, List.map_cons, Ir.Expr.eval,
      bytes, topics s.vars m env]
    refine runs () bound s _ _ ?_ (heap.machine rfl) ?_ hold.2
      (scope.later (Retains.scratch (fun _ _ => rfl) rfl))
    · refine Env.cons ((rep_flat (τ := Ty.unit) rfl () []).mpr rfl) fun q mem => ?_
      exact env.machine rfl rfl q (sub₂ q (sub' q mem))
    · apply World.log world <;> try rfl
      simp only [Emitted.topics, Emitted.data]
      rw [plain]
      rfl
  · intro st hold vs hvs
    refine hold.2 () _ ?_
    rw [Stmt.run, hvs]
    rfl
  · intro st _
    rw [Stmt.run]
    cases xs₁.values S.ctx <;> rfl

end Setting

end Omegyu.Compile.Sim
