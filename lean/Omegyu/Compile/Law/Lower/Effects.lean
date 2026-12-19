import Omegyu.Compile.Law.Lower.Expressions
import Omegyu.Compile.Law.Lower.Stmt
import Omegyu.Compile.Law.Lower.Kept
import Omegyu.Compile.Law.Codec.Encoded
import Omegyu.Logic.Abi

/-!
# Arguments and errors

`args_sat` evaluates arguments in order. `encoded_sat` supplies their ABI
bytes to the consumer. `reverts_ok` proves the revert carries the exact
selector and data of the source failure.

Reverting with just the first four bytes broke `reverts_ok` in a
copy of the statement compiler. The unchanged copy checked.
-/

namespace Omegyu.Compile.Sim

open LowerM

namespace Setting

/-- Reverting with no data reverts with the data of a refusal. -/
theorem run_revertEmpty (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine) :
    revertEmpty.run c s m = .reverted .empty := by
  have none : Ir.Cells.hit c.cells 0 0 = false := Ir.hit_nothing c.cells 0
  simp only [revertEmpty, lit, Ir.Code.run, Ir.Expr.eval, BitVec.toNat_ofNat, Nat.zero_mod, none,
    Bool.false_eq_true, ↓reduceIte]
  rfl

variable {S : Setting} {ι : Operand}

/-- The code of arguments computes them in order and hands on their words,
each a source variable's. -/
theorem args_sat {Γ : Pairs Ty.denote Words} :
    {τs : List Ty} → {xs₁ : Args Ty.denote τs} → {xs₂ : Args Words τs} →
    Args.Related Γ xs₁ xs₂ →
    ∀ (Γ' : Pairs Ty.denote Words), (∀ q ∈ Γ, q ∈ Γ') → ∀ (g : Lowering)
      (use : List (List Ir.Expr) → LowerM Ir.Code) (P : Values τs → State → Prop)
      (R : Values τs → State → Except Failure (S.β × State)), S.Ready g → Below Γ' g.nextVar →
      (∀ Γ'' each vs g₁, (∀ q ∈ Γ', q ∈ Γ'') → g.Le g₁ → Below Γ'' g₁.nextVar →
        Each Γ'' τs each vs →
        Sat (use each) g₁ fun code g₂ =>
          S.Runs Γ'' g₂.scratch code (fun st => xs₁.values S.ctx = .ok vs ∧ P vs st) (R vs)) →
      Sat (args xs₂ use) g fun code g' =>
        S.Runs Γ' g'.scratch code (fun st => ∀ vs, xs₁.values S.ctx = .ok vs → P vs st)
          fun st => (xs₁.values S.ctx).bind (R · st)
  | [], (), (), _, Γ', _, g, use, P, R, ready, below, cont => by
    simp only [args]
    refine (cont Γ' [] () g (fun _ m => m) (.refl g) below .nil).mono fun code g' runs =>
      runs.conv (fun st hold => ⟨rfl, hold () rfl⟩) fun _ _ => rfl
  | τ :: τs, (x₁, xs₁), (x₂, xs₂), ⟨relx, relxs⟩, Γ', sub, g, use, P, R, ready, below,
    cont => by
    simp only [args]
    refine (expr_ok relx Γ' sub g _
      (fun v st => ∀ vs, xs₁.values S.ctx = .ok vs →
        Args.values (τs := τ :: τs) (x₁, xs₁) S.ctx = .ok (v, vs) ∧ P (v, vs) st)
      (fun v st => (xs₁.values S.ctx).bind fun vs => R (v, vs) st) false ready below ?_).mono
      fun code g' runs => runs.conv ?_ ?_
    · intro ws g₁ le₁ reads
      refine Sat.forall (someOf τ) fun v => ?_
      refine args_sat relxs (⟨τ, v, ws⟩ :: Γ') (fun q m => List.mem_cons_of_mem _ (sub q m)) g₁
        _ (fun vs st => Args.values (τs := τ :: τs) (x₁, xs₁) S.ctx = .ok (v, vs) ∧ P (v, vs) st)
        (fun vs st => R (v, vs) st) (ready.mono le₁) (Below.cons reads (below.mono le₁.vars)) ?_
      intro Γ'' each vs g₂ sub' le₂ below₂ each'
      exact (cont Γ'' (ws :: each) (v, vs) g₂ (fun q m => sub' q (List.mem_cons_of_mem _ m))
        (le₁.trans le₂) below₂ (.cons (sub' _ List.mem_cons_self) each')).mono
        fun code g₃ runs => runs.conv (fun _ hold => hold.2) fun _ _ => rfl
    · intro st hold v hv vs hvs
      have values : Args.values (τs := τ :: τs) (x₁, xs₁) S.ctx = .ok (v, vs) := by
        simp only [Args.values, hv, hvs]
        rfl
      exact ⟨values, hold (v, vs) values⟩
    · intro st _
      simp only [Args.values]
      cases x₁.eval S.ctx <;> try rfl
      cases xs₁.values S.ctx <;> rfl

/-- A payload can be consumed immediately, with all live values and
joins still available. Fresh variables can hold its offset and size. -/
theorem encoded_sat {Γ : Pairs Ty.denote Words} {τs : List Ty} {each : List (List Ir.Expr)}
    {vs : Values τs} {sel : Option U256}
    (args : Each Γ τs each vs) {g : Lowering} (below : Below Γ g.nextVar)
    {use : Ir.Expr → Ir.Expr → LowerM Ir.Code} {P : State → Prop}
    {R : State → Except Failure (S.β × State)}
    (cont : ∀ offset size g₁, g.Le g₁ → Reads g₁.nextVar [offset] → Reads g₁.nextVar [size] →
      Sat (use offset size) g₁ fun k g₂ =>
        g₂.scratch ≤ S.lo → ∀ s st m, Env S.c Γ s.vars m S.floor → Heap S.c S.lo m →
          World S.l S.used S.models st m → P st → S.Active s.joins s.next m →
          Codec.Available S.c s.vars m offset size (Codec.wireBytes sel (Values.encode τs vs)) →
          Final S.ok (k.run S.c s m) (R st)) :
    Sat (encoded sel τs each.flatten use) g fun code g' => S.Runs Γ g'.scratch code P R := by
  let pre (st : State) (s : Ir.Scope) (m : Ir.Machine) :=
    Env S.c Γ s.vars m S.floor ∧ Heap S.c S.lo m ∧ World S.l S.used S.models st m ∧
      P st ∧ S.Active s.joins s.next m
  let post (st : State) (_ : Lowering) (o : Ir.Outcome) := Final S.ok o (R st)
  refine (Sat.forall (default : State) fun st =>
    Codec.encoded_does (S := S) (pre := pre st) (post := post st) sel vs (fun _ _ exceeds => .inl exceeds)
      (fun s m v w lt ⟨env, rest⟩ => ⟨env.set below lt w, rest⟩) (Each.reads below args)
      (fun s m h => ⟨h.2.1, Each.leaves h.1 args⟩) ?_).mono
    fun _ _ runs bound s st m env heap world hold scope =>
      runs st s m ⟨env, heap, world, hold, scope⟩ bound
  intro offset size g₁ le ro rs
  refine (cont offset size g₁ le ro rs).mono fun _ _ runs => ?_
  rintro s m ⟨⟨m₀, ⟨env, heap, world, hold, scope⟩, rest, keep⟩, data⟩ bound
  refine runs bound s st m (keep.env env) ?_ ?_ hold (scope.later keep) data
  · rw [rest]
    exact heap.machine rfl
  · rw [rest]
    exact world.machine rfl rfl rfl rfl rfl

/-- The revert data matches the failure for the given arguments. -/
theorem reverts_ok :
  ∀ {Γ : Pairs Ty.denote Words} {τ : Ty} (e : ErrorDecl) {xs₁ : Args Ty.denote e.params}
    {xs₂ : Args Words e.params}, Args.Related Γ xs₁ xs₂ →
    ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → ∀ tail,
      S.StmtOk Γ' (.revert (ι := ι) (τ := τ) e xs₁) (.revert e xs₂) tail := by
  intro Γ τ e xs₁ xs₂ rel Γ' sub tail g use P K ready below ok
  simp only [stmt]
  refine (args_sat rel Γ' sub g _ (fun _ _ => True)
    (fun vs _ => .error (Failure.error e (Values.encode e.params vs))) ready below ?_).mono
    fun code g' runs => runs.conv (fun _ _ _ _ => trivial) ?_
  · intro Γ'' each vs g₁ sub' le₁ below₁ each'
    refine encoded_sat each' below₁ ?_
    intro offset size g₂ _ _ _
    refine Sat.pure' ?_
    rintro _ s st m _ _ _ _ _ ⟨miss, data⟩
    simp only [Ir.Code.run, miss, Bool.false_eq_true, ↓reduceIte, data]
    exact .inr rfl
  · intro st _
    simp only [Stmt.run, Args.encoded_eq_encode]
    cases xs₁.values S.ctx with
    | error => rfl
    | ok vs => rfl

end Setting

end Omegyu.Compile.Sim
