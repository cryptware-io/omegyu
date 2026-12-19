import Omegyu.Compile.Law.Lower.Expressions
import Omegyu.Compile.Law.Lower.CallReply

/-!
# Calls through a signature

`call_ok`: the code of a call through a signature
computes the account, the ether (`ether_sat`) and the
arguments, writes the selector and the encoded arguments,
calls, bubbles a failure up with its data, and otherwise reads the answer
as `received` does (`reply_sat`), in the state the oracle answers, or
the state before for a view call.

Only the request obtained after evaluating the target, ether and
arguments needs `Interacts`. A zero-word result requires an explicit
code check.

Mutations of isolated copies of `invoke` rejected by `invoke_sat`.
The unmodified copy passes.

| Change | Observable difference |
|---|---|
| Test for one result word instead of zero | A missing account can accept a procedure call |
| Read the code size at address zero | The check uses the wrong account |
| Copy only 32 bytes | A tuple can read stale scratch words |
| Read from byte 28 for every call | Dynamic input can start above scratch memory |
| Always issue CALL | A view can change state |
| Replace `.bubble` by `revertEmpty` | The callee's error data is lost |
-/

namespace Omegyu.Compile.Sim

open LowerM

namespace Setting

variable {S : Setting} {ι : Operand}

/-- The code of the ether a call carries computes it, `0` when there is
none, and goes on with an expression of it.  `ether` is that code, given
by what it is for each form of the ether. -/
theorem ether_sat {Γ : Pairs Ty.denote Words} {mu : Mutability} {e₁ : Ether Ty.denote mu}
    {e₂ : Ether Words mu} (re : Ether.Related Γ e₁ e₂)
    {ether : (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code} {k : Ir.Expr → LowerM Ir.Code}
    (none : e₂ = .none → ether k = k (lit 0))
    (some : ∀ amount p, e₂ = .some amount p →
      ether k = expr amount fun ws => do k (← oneWord "an amount" ws))
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ') {g : Lowering}
    (ready : S.Ready g) (below : Below Γ' g.nextVar) {Q : U256 → State → Prop}
    {R : U256 → State → Except Failure (S.β × State)}
    (cont : ∀ Γ'' g₁ x e, (∀ p ∈ Γ', p ∈ Γ'') → g.Le g₁ → Below Γ'' g₁.nextVar →
      (∀ ρ m, Env S.c Γ'' ρ m S.floor → x.eval S.c ρ = e) → (mu = .payable ∨ e = 0) →
      Sat (k x) g₁ fun code g₂ => S.Runs Γ'' g₂.scratch code (Q e) (R e)) :
    Sat (ether k) g fun code g' =>
      S.Runs Γ' g'.scratch code (fun st => ∀ e, e₁.eval S.ctx = .ok e → Q e st)
        fun st => (e₁.eval S.ctx).bind fun e => R e st := by
  cases re with
  | none =>
    rw [none rfl]
    exact (cont Γ' g (lit 0) 0 (fun _ mem => mem) (.refl g) below (fun _ _ _ => rfl)
      (.inr rfl)).mono fun _ _ runs => runs.conv (fun _ hold => hold 0 rfl) fun _ _ => rfl
  | some payable ra =>
    rw [some _ payable rfl]
    refine (expr_ok ra Γ' sub g _ Q R false ready below ?_).mono
      fun _ _ runs => runs.conv (fun _ hold => hold) fun _ _ => rfl
    intro ws g₁ le₁ reads
    refine Sat.forall (someOf .u256) fun e => Sat.bind (oneWord_sat fun x hx => ?_)
    subst hx
    exact cont _ g₁ x e (fun _ mem => List.mem_cons_of_mem _ mem) le₁
      (Below.cons reads (below.mono le₁.vars))
      (fun ρ m env => by rw [env.word rfl List.mem_cons_self, wordOf_u256]) (.inl payable)

/-- A request whose arguments and account are already evaluated preserves
all live values through request encoding and reply decoding. -/
theorem invoke_sat {gas : CallGas} (sig : Sig)
    {Γ : Pairs Ty.denote Words} {a : Address} {e : U256}
    {to sent : Ir.Expr} {each : List (List Ir.Expr)} {vs : Values sig.params}
    (each' : Each Γ sig.params each vs)
    (value : ∀ ρ m, Env S.c Γ ρ m S.floor → sent.eval S.c ρ = e)
    (pay : sig.mutability = .payable ∨ e = 0) {g : Lowering}
    (below : Below (⟨.address, a, [to]⟩ :: Γ) g.nextVar)
    {use : Use} {P : sig.result.denote → State → Prop}
    {K : sig.result.denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk (⟨.address, a, [to]⟩ :: Γ) g use P K) :
    Sat (invoke gas sig to sent each use) g fun code g' =>
      S.Runs (⟨.address, a, [to]⟩ :: Γ) g'.scratch code
        (fun st => Interacts (World S.l S.used S.models) S.ctx S.c.toChildren
          (.call ⟨a, e, .method sig (Values.encode sig.params vs)⟩ gas) st ∧
        ∀ r, callNext gas S.ctx sig a e (Values.encode sig.params vs) st = .ok r →
          P r.1 r.2)
        fun st => (callNext gas S.ctx sig a e (Values.encode sig.params vs) st).bind fun r =>
          K r.1 r.2 := by
  unfold invoke
  refine encoded_sat (Each.mono (fun p mem => List.mem_cons_of_mem _ mem) each') below ?_
  intro offset size g₅ le₅ ro rs
  have le := le₅.trans (le_fresh g₅)
  refine Sat.bind (Sat.freshVar' (Sat.bind
    ((sat_withLe (reply_sat (below.mono le.vars) (ok.mono le))).mono ?_)))
  rintro answered g₆ ⟨le₆, out, runs⟩
  refine (guard_call (gas := gas) (S := S) (below.mono (le.trans le₆).vars)
    sig to (.call g₅.nextVar ⟨.ofView sig.view, gas⟩ to sent offset size
      (lit 0) (lit (replyBytes sig.result)) (.branch (.var g₅.nextVar) answered .bubble))
    a e (Values.encode sig.params vs) K).mono ?_
  rintro checked g₇ ⟨same, check⟩ bound s st m env heap world hold scope input
  rw [same] at bound
  have small := Nat.lt_of_le_of_lt heap.low heap.high
  have copied := Nat.le_trans out bound
  refine check s st m env world hold.1 ?_ ?_
  · rw [env.word rfl List.mem_cons_self, setWidth_wordOf_address]
  intro ρ updated stable guarded
  have eq (x : Ir.Expr) (rx : Reads g₅.nextVar [x]) :
      x.eval S.c ρ = x.eval S.c s.vars := by
    apply Ir.Expr.eval_congr
    intro v free
    exact stable v (Nat.lt_of_lt_of_le (rx x List.mem_cons_self v free)
      ((le_fresh g₅).trans le₆).vars)
  refine run_called S world hold.1 ?_ (value ρ m updated.tail) ?_ ?_ copied small guarded ?_
  · rw [updated.word rfl List.mem_cons_self, setWidth_wordOf_address]
  · intro view
    refine pay.resolve_left fun payable => ?_
    simp only [Sig.view, payable, decide_eq_true_eq, reduceCtorEq] at view
  · unfold Codec.Available
    rw [eq offset ro, eq size rs]
    exact input
  · intro ws st' after few made world'
    let next := answeredOn m ws (replyBytes sig.result) after
    have keep : ∀ i, S.floor ≤ i → m.memory i = next.memory i := by
      intro i hi
      have := S.scratch_le_floor
      exact (Ir.Memory.write_apart _ (.inr (by simp only [ByteArray.size_extract]; omega))).symm
    have preserved : Retains S.floor m next := Retains.scratch keep rfl
    have moved := preserved.env updated
    exact runs ws few bound
      { s with vars := ρ.set g₅.nextVar 1 } _ next
      (moved.set below le₅.vars 1) (heap.machine rfl) world'
      (fun v hv => hold.2 _ (made v hv))
      (scope.later preserved)
      ⟨rfl, Codec.holds_write _ _ _⟩

/-- The code of a call through a signature
runs as the call does. -/
theorem call_ok {gas : CallGas} {Γ : Pairs Ty.denote Words} {sig : Sig} {t₁ : Expr Ty.denote .address}
    {t₂ : Expr Words .address} {e₁ : Ether Ty.denote sig.mutability}
    {e₂ : Ether Words sig.mutability} {xs₁ : Args Ty.denote sig.params}
    {xs₂ : Args Words sig.params}
    (rt : Expr.Related Γ t₁ t₂) (re : Ether.Related Γ e₁ e₂)
    (rxs : Args.Related Γ xs₁ xs₂)
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ') (tail : Bool) :
    S.StmtOk (ι := ι) Γ' (.call t₁ sig e₁ xs₁ gas) (.call t₂ sig e₂ xs₂ gas) tail := by
  intro g use P K ready below ok
  simp only [stmt]
  let Q : Address → U256 → State → Prop := fun a e st => ∀ vs, xs₁.values S.ctx = .ok vs →
    Interacts (World S.l S.used S.models) S.ctx S.c.toChildren
      (.call ⟨a, e, .method sig (Values.encode sig.params vs)⟩ gas) st ∧
    ∀ r, callNext gas S.ctx sig a e (Values.encode sig.params vs) st = .ok r → P r.1 r.2
  let R : Address → U256 → State → Except Failure (S.β × State) := fun a e st =>
    (xs₁.values S.ctx).bind fun vs =>
      (callNext gas S.ctx sig a e (Values.encode sig.params vs) st).bind fun r => K r.1 r.2
  refine (expr_ok rt Γ' sub g _ (fun a st => ∀ e, e₁.eval S.ctx = .ok e → Q a e st)
    (fun a st => (e₁.eval S.ctx).bind fun e => R a e st) false ready below ?_).mono
    fun code g' runs => runs.conv ?_ ?_
  · intro ts g₁ le₁ reads₁
    refine Sat.forall (someOf .address) fun a => ?_
    dsimp only
    refine ether_sat re (fun same => by subst same; rfl) (fun _ _ same => by subst same; rfl)
      _ (fun p mem => List.mem_cons_of_mem _ (sub p mem))
      (ready.mono le₁) (Below.cons reads₁ (below.mono le₁.vars)) ?_
    intro Γ₂ g₂ x e sub₂ le₂ below₂ value pay
    refine (args_sat rxs Γ₂ (fun p mem => sub₂ p (List.mem_cons_of_mem _ (sub p mem))) g₂ _
      (fun vs st => Interacts (World S.l S.used S.models) S.ctx S.c.toChildren
          (.call ⟨a, e, .method sig (Values.encode sig.params vs)⟩ gas) st ∧
        ∀ r, callNext gas S.ctx sig a e (Values.encode sig.params vs) st = .ok r →
        P r.1 r.2)
      (fun vs st => (callNext gas S.ctx sig a e (Values.encode sig.params vs) st).bind
        fun r => K r.1 r.2) (ready.mono (le₁.trans le₂)) below₂ ?_).mono
      fun code g₃ runs => runs.conv ?_ ?_
    · intro Γ₃ each vs g₃ sub₃ le₃ below₃ each'
      refine Sat.bind (oneWord_sat fun y hy => ?_)
      subst hy
      have mem : ⟨.address, a, [] ++ y :: []⟩ ∈ Γ₃ := sub₃ _ (sub₂ _ List.mem_cons_self)
      refine named_sat mem below₃ fun to g₄ le₄ below₄ => ?_
      have sub₄ : ∀ p ∈ Γ', p ∈ (⟨.address, a, [] ++ to :: []⟩ :: Γ₃) := fun p mem =>
        List.mem_cons_of_mem _ (sub₃ _ (sub₂ _ (List.mem_cons_of_mem _ mem)))
      refine (invoke_sat sig each' (fun ρ m env => value ρ m fun p mem =>
        env p (sub₃ _ mem)) pay below₄
        ((ok.weaken sub₄).mono (le₁.trans (le₂.trans (le₃.trans le₄))))).mono ?_
      exact fun _ _ runs => runs.conv (fun _ hold => hold.2) fun _ _ => rfl
    · intro st hold vs hv
      exact hold vs hv
    · intro st _
      rfl
  · intro st hold a ha e he vs hv
    refine ⟨hold.1 a ha e he vs hv, ?_⟩
    intro r hr
    refine hold.2 r.1 r.2 ?_
    rw [run_call, ha, he, Args.encoded_eq_encode, hv]
    simp only [Except.bind, Except.map]
    exact hr
  · intro st _
    simp only [R]
    rw [run_call, Args.encoded_eq_encode]
    cases t₁.eval S.ctx <;> cases e₁.eval S.ctx <;> cases xs₁.values S.ctx <;>
      simp only [Except.bind, Except.map]

end Setting

end Omegyu.Compile.Sim
