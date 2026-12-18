import Omegyu.Compile.Law.Lower.Arith

/-!
# Operands of expressions

What `Setting.expr_ok` (`Expressions.lean`) is built from: each operand's
value becomes a source variable of the code that follows it (`seq_ok`),
an environment value is one word, and the laws of negation and of
equality of one word.

On isolated copies, reading the caller for the fee recipient, the blob
base fee for the base fee or the block number for the gas limit each
broke `envExpr_eval`. Reading the gas limit for the effective gas price
also broke it. Reading a blob hash at a block height broke
`hashInput_eval`. The unchanged controls passed.
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- A value of every type, to quantify over the values of an operand. -/
def someOf (τ : Ty) : τ.denote := τ.decode []

theorem constant_flat {τ : Ty} (flat : τ.flat = true) (v : τ.denote) (use : Use) :
    constant τ v use = use ((τ.encode v).map .lit) := by
  rcases Ty.flat_cases flat with word | ⟨ns, rfl⟩
  · rcases Ty.word_cases word with rfl | rfl | ⟨n, rfl⟩ <;> rfl
  · rfl

theorem Reads.lits (n : Nat) (ws : List U256) : Reads n (ws.map .lit) := by
  intro e mem v free
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp mem
  simp [Ir.Expr.free] at free

theorem Reads.env (n : Nat) (e : Ir.Env) : Reads n [.env e] := by
  intro w mem v free
  simp only [List.mem_singleton] at mem
  subst mem
  simp [Ir.Expr.free] at free

/-- The code of a context variable reads its word. -/
theorem envExpr_eval {ctx : Context} {c : Ir.Context} (facts : Facts ctx c) {τ : Ty}
    (v : EnvVar τ) (ρ : Ir.Vars) : (envExpr v).eval c ρ = wordOf τ (v.eval ctx) := by
  cases v <;> simp only [envExpr, Ir.Expr.eval, Ir.Env.eval, EnvVar.eval, facts.address,
    facts.caller, facts.origin, facts.callvalue, facts.sameBlock, facts.sameTx] <;>
    first | rfl | exact (BitVec.setWidth_eq _).symm

/-- An indexed environment read takes the full index and returns a bytes32 word. -/
theorem hashInput_eval {ctx : Context} {c : Ir.Context} (facts : Facts ctx c)
    (op : EnvHash) (index : U256) :
    (hashInput op).eval c index = op.eval ctx.toEnv index := by
  cases op <;> simp only [hashInput, Ir.Input.eval, EnvHash.eval, facts.sameBlock,
    facts.sameTx]

theorem envExpr_env {τ : Ty} (v : EnvVar τ) : ∃ e, envExpr v = .env e := by
  cases v <;> exact ⟨_, rfl⟩

theorem envVar_word {τ : Ty} (v : EnvVar τ) : τ.word = true := by
  cases v <;> rfl

/-- A bind of `Except` and then a continuation, as two. -/
theorem bind_bind {α γ δ ε : Type} (x : Except ε α) (f : α → Except ε γ)
    (k : γ → Except ε δ) : (x >>= f).bind k = x.bind fun a => (f a).bind k := by
  cases x <;> rfl

namespace Setting

variable {S : Setting}

/-- Two operands in turn: the code of the second runs where the first's
value is a source variable, and the rest where both are. -/
theorem seq_ok {Γ : Pairs Ty.denote Words} {a b : Ty} {x₁ : Expr Ty.denote a} {x₂ : Expr Words a}
    {y₁ : Expr Ty.denote b} {y₂ : Expr Words b}
    (okx : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' x₁ x₂)
    (oky : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' y₁ y₂)
    {g : Lowering} (ready : S.Ready g) (below : Below Γ g.nextVar)
    (body : List Ir.Expr → List Ir.Expr → LowerM Ir.Code)
    (Q : a.denote → b.denote → State → Prop)
    (R : a.denote → b.denote → State → Except Failure (S.β × State))
    (step : ∀ (Γ' : Pairs Ty.denote Words) g' (u : a.denote) (w : b.denote) xs ys,
      ⟨a, u, xs⟩ ∈ Γ' → ⟨b, w, ys⟩ ∈ Γ' → (∀ p ∈ Γ, p ∈ Γ') → Below Γ' g'.nextVar → g.Le g' →
        Sat (body xs ys) g' fun code g'' => S.Runs Γ' g''.scratch code (Q u w) (R u w)) :
    Sat (expr x₂ fun xs => expr y₂ fun ys => body xs ys) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ u, x₁.eval S.ctx = .ok u → ∀ w, y₁.eval S.ctx = .ok w → Q u w st)
        fun st => (x₁.eval S.ctx).bind fun u => (y₁.eval S.ctx).bind fun w => R u w st := by
  refine okx Γ (fun _ mem => mem) g _ (fun u st => ∀ w, y₁.eval S.ctx = .ok w → Q u w st)
    (fun u st => (y₁.eval S.ctx).bind fun w => R u w st) false ready below ?_
  intro xs g₁ le₁ readsx
  refine Sat.forall (someOf a) fun u => ?_
  have sub₁ : ∀ p ∈ Γ, p ∈ (⟨a, u, xs⟩ :: Γ) := fun _ mem => List.mem_cons_of_mem _ mem
  refine oky _ sub₁ g₁ _ (Q u) (R u) false (ready.mono le₁)
    (Below.cons readsx (below.mono le₁.vars)) ?_
  intro ys g₂ le₂ readsy
  refine Sat.forall (someOf b) fun w => ?_
  refine step _ g₂ u w xs ys (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    (fun p mem => List.mem_cons_of_mem _ (sub₁ p mem))
    (Below.cons readsy ((Below.cons readsx (below.mono le₁.vars)).mono le₂.vars))
    (le₁.trans le₂)

theorem Runs.bind {Γ : Pairs Ty.denote Words} {n : Nat} {code : Ir.Code} {α γ : Type}
    {x : Except Failure α} {f : α → Except Failure γ} {P : γ → State → Prop}
    {K : γ → State → Except Failure (S.β × State)}
    (runs : S.Runs Γ n code (fun st => ∀ a, x = .ok a → ∀ v, f a = .ok v → P v st)
      fun st => x.bind fun a => (f a).bind (K · st)) :
    S.Runs Γ n code (fun st => ∀ v, (x >>= f) = .ok v → P v st)
      fun st => (x >>= f).bind (K · st) :=
  runs.conv (fun _ hold a ha v hv => hold v (by subst ha; exact hv))
    fun _ _ => (bind_bind x f _).symm

theorem Runs.bind₂ {Γ : Pairs Ty.denote Words} {n : Nat} {code : Ir.Code} {α γ δ : Type}
    {x : Except Failure α} {y : Except Failure γ} {f : α → γ → Except Failure δ}
    {P : δ → State → Prop} {K : δ → State → Except Failure (S.β × State)}
    (runs : S.Runs Γ n code
      (fun st => ∀ a, x = .ok a → ∀ b, y = .ok b → ∀ v, f a b = .ok v → P v st)
      fun st => x.bind fun a => y.bind fun b => (f a b).bind (K · st)) :
    S.Runs Γ n code (fun st => ∀ v, (x >>= fun a => y >>= fun b => f a b) = .ok v → P v st)
      fun st => (x >>= fun a => y >>= fun b => f a b).bind (K · st) :=
  runs.conv (fun _ hold a ha b hb v hv => hold v (by subst ha hb; exact hv))
    fun _ _ => by cases x <;> cases y <;> rfl

/-- Equality of one-word values, from leaves that are known to be one word
only when the code runs. -/
theorem equal_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {τ : Ty} (word : τ.word = true)
    {u w : τ.denote} {xs ys : List Ir.Expr} (mx : ⟨τ, u, xs⟩ ∈ Γ) (my : ⟨τ, w, ys⟩ ∈ Γ)
    (below : Below Γ g.nextVar) {use : Use} {P : Ty.bool.denote → State → Prop}
    {K : Ty.bool.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (equal τ xs ys fun same => use [same]) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, (BinOp.eq (τ := τ)).eval u w = .ok v → P v st)
        fun st => ((BinOp.eq (τ := τ)).eval u w).bind (K · st) := by
  have unfold : equal τ xs ys (fun same => use [same]) =
      (do use [.bin .eq (← oneWord "a word" xs) (← oneWord "a word" ys)]) := by
    rcases Ty.word_cases word with rfl | rfl | ⟨n, rfl⟩ <;> rfl
  rw [unfold]
  refine Sat.bind (oneWord_sat fun x hx => Sat.bind (oneWord_sat fun y hy => ?_))
  subst hx hy
  have := eq_sat word mx my below ok
  rwa [equal_word word] at this

theorem not_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {u : Bool} {xs : List Ir.Expr}
    (mx : ⟨.bool, u, xs⟩ ∈ Γ) (below : Below Γ g.nextVar) {use : Use}
    {P : Ty.bool.denote → State → Prop}
    {K : Ty.bool.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (unOp .not xs use) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ v, UnOp.not.eval u = .ok v → P v st)
        fun st => (UnOp.not.eval u).bind (K · st) := by
  simp only [unOp]
  refine Sat.bind (oneWord_sat fun x hx => ?_)
  subst hx
  refine (ok.apply (Reads.un (below _ mx)) (v := !u) fun ρ m env =>
    (rep_word rfl).mpr ⟨_, rfl, ?_⟩).mono fun _ _ runs =>
      runs.conv (fun _ hold => hold _ rfl) fun _ _ => rfl
  simp only [Ir.Expr.eval, Ir.Op1.eval, env.word rfl mx, wordOf_bool]
  cases u <;> rfl

end Setting

end Omegyu.Compile.Sim
