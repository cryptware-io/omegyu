import Omegyu.Compile.Law.Lower.Expressions
import Omegyu.Compile.Law.Lower.CallWorld

/-!
# Ether sent and ether held

`transfer_ok`: the code of a transfer computes the account and the amount,
calls the account with the amount and no data and resumes in the state
the oracle answers. On failure it either propagates the exact bytes or
continues with a false flag and the original world.
`balance_ok`: the code of a balance reads the ether the account holds,
the contract's own when it names the contract.

Replayed on 2026-12-14 with a passing control. Checking the call kind
before the amount keeps the static-call mismatch visible without unfolding
the interpreter.

| Change | Rejected by |
|---|---|
| a transfer as a static call (`.call ok .static …`) | `transfer_ok` |
| a transfer's failure an empty revert (`revertEmpty` for `.bubble`) | `transfer_ok` |
| a true flag after refusal, or a bubble in flag mode (December 16) | `run_sent` |
| zero in place of the payment expression (December 16) | `transfer_ok` |
| a balance of the contract always (`.env .address` for the account) | `balance_ok` |
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- What the source does once a transfer's account and amount are known:
the ether moves, then the account answers as the oracle does. -/
def sentNext (gas : CallGas) (ctx : Context) (to : Address) (sent : U256) (s : State) (status : CallStatus) :
    Except Failure (status.result.denote × State) :=
  let i : Interaction := ⟨to, sent, .ether⟩
  status.finish s (s.calling false ctx.self i gas >>= ctx.oracle.respond ⟨ctx.toEnv, gas⟩ i)

theorem run_transfer {ι : Operand} {gas : CallGas} {status : CallStatus} (ctx : Context)
    (t : Expr Ty.denote .address) (a : Expr Ty.denote .u256) (s : State) :
    (Stmt.transfer (ι := ι) t a gas status).run ctx s =
      (t.eval ctx).bind fun to => (a.eval ctx).bind fun sent => sentNext gas ctx to sent s status := rfl

namespace Setting

variable {S : Setting} {ι : Operand}

/-- CALL leaves one on the stack in the only case that proceeds in
bubble mode. Flag mode retains the exact result. -/
def statusWord : (status : CallStatus) → status.result.denote → U256
  | .bubble, _ => 1
  | .flag, v => Ir.ofBool v

/-- The `call` instruction of a transfer, with no data, ends as the
source's transfer does, given that the code after it goes on. -/
theorem run_sent {gas : CallGas} {status : CallStatus} {a : Address} {e : U256} {st : State} {m : Ir.Machine} {s : Ir.Scope}
    {ok : Ir.Var} {to sent : Ir.Expr} {rest : Ir.Code}
    {K : status.result.denote → State → Except Failure (S.β × State)} (world : World S.l S.used S.models st m)
    (covered : Interacts (World S.l S.used S.models) S.ctx S.c.toChildren (.call ⟨a, e, .ether⟩ gas) st)
    (target : (to.eval S.c s.vars).setWidth 160 = a) (value : sent.eval S.c s.vars = e)
    (ans : ∀ v st' output after, sentNext gas S.ctx a e st status = .ok (v, st') →
      World S.l S.used S.models st' after →
      Final S.ok (rest.run S.c { s with vars := s.vars.set ok (statusWord status v) }
        { after with returned := output, memory := m.memory, heap := m.heap }) (K v st')) :
    Final S.ok ((Ir.Code.call ok ⟨.ordinary, gas⟩ to sent (lit 0) (lit 0) (lit 0) (lit 0)
      (checkStatus ok rest status)).run S.c s m)
      ((sentNext gas S.ctx a e st status).bind fun r => K r.1 r.2) := by
  have n0 : (BitVec.ofNat 256 0).toNat = 0 := rfl
  have input : m.memory.read 0 0 = Request.ether.data := by apply ByteArray.ext; rfl
  have empty : ∀ output : ByteArray, output.extract 0 (min 0 output.size) = .empty := by
    intro output; apply ByteArray.ext; simp
  have self : S.c.address = S.ctx.self := S.facts.address
  simp only [Ir.Code.run, lit, Ir.Expr.eval, n0, Ir.Cells.hit_zero, Bool.false_eq_true,
    ↓reduceIte, input, target, value, Machine.called_eq, Ir.CallKind.noTransfer, self, empty,
    Ir.Memory.write_empty, ByteArray.size_empty]
  simp only [sentNext, State.calling, Bool.false_eq_true, ↓reduceIte]
  have one : (1 : U256) ≠ 0 := by decide
  rcases (world.record (.call ⟨a, e, .ether⟩ gas)).pay a e with
    ⟨paid, made, mp, sp, w⟩ | ⟨mp, sp⟩
  · simp only [mp, sp, bind, Except.bind]
    have answers := (covered made sp).respond .ordinary paid w rfl (by simp [MissingCode])
    cases hc : S.c.call ⟨.ordinary, gas⟩ a e Request.ether.data paid with
    | returned output after =>
      cases ho : S.ctx.oracle.respond ⟨S.ctx.toEnv, gas⟩ ⟨a, e, .ether⟩ made with
      | ok r =>
        obtain ⟨ws, st'⟩ := r
        simp only [hc, ho] at answers
        obtain ⟨_, w'⟩ := answers
        cases status <;>
          simp only [checkStatus, Ir.Code.run, Ir.Expr.eval, Ir.Vars.set, Ir.ofBool, ↓reduceIte,
            ne_eq, one, not_false_eq_true, CallStatus.finish, bind, Except.bind, pure, Except.pure]
        · exact ans () st' _ after (by
            simp [sentNext, State.calling, bind, Except.bind, sp, ho, CallStatus.finish, pure, Except.pure]) w'
        · exact ans true st' _ after (by
            simp [sentNext, State.calling, bind, Except.bind, sp, ho, CallStatus.finish]) w'
      | error f => simp only [hc, ho] at answers
    | reverted data =>
      cases ho : S.ctx.oracle.respond ⟨S.ctx.toEnv, gas⟩ ⟨a, e, .ether⟩ made with
      | ok r => simp only [hc, ho] at answers
      | error f =>
        simp only [hc, ho] at answers
        cases status with
        | bubble =>
          simp only [checkStatus, Ir.Code.run, Ir.Expr.eval, Ir.Vars.set, Ir.ofBool, ↓reduceIte,
            ne_eq, Final, CallStatus.finish, bind, Except.bind]
          exact .inr answers
        | flag =>
          exact ans false st data m (by
            simp [sentNext, State.calling, bind, Except.bind, sp, ho, CallStatus.finish]) world
  · simp only [mp, sp, bind, Except.bind]
    cases status with
    | bubble =>
      simp only [checkStatus, Ir.Code.run, Ir.Expr.eval, Ir.Vars.set, Ir.ofBool, ↓reduceIte,
        ne_eq, Final, CallStatus.finish, bind, Except.bind]
      exact .inr rfl
    | flag =>
      exact ans false st .empty m (by
        simp [sentNext, State.calling, bind, Except.bind, sp, CallStatus.finish]) world

/-- A compiled transfer agrees with the source transfer. -/
theorem transfer_ok {gas : CallGas} {status : CallStatus} {Γ : Pairs Ty.denote Words} {t₁ : Expr Ty.denote .address}
    {t₂ : Expr Words .address} {a₁ : Expr Ty.denote .u256} {a₂ : Expr Words .u256}
    (rt : Expr.Related Γ t₁ t₂) (ra : Expr.Related Γ a₁ a₂)
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ') (tail : Bool) :
    S.StmtOk (ι := ι) Γ' (.transfer t₁ a₁ gas status) (.transfer t₂ a₂ gas status) tail := by
  intro g use P K ready below ok
  simp only [stmt]
  refine (seq_ok (fun Γ'' sub' => expr_ok rt Γ'' fun p mem => sub' p (sub p mem))
    (fun Γ'' sub' => expr_ok ra Γ'' fun p mem => sub' p (sub p mem)) ready below _
    (fun to e st => Interacts (World S.l S.used S.models) S.ctx S.c.toChildren (.call ⟨to, e, .ether⟩ gas) st ∧
      ∀ r, sentNext gas S.ctx to e st status = .ok r → P r.1 r.2)
    (fun to e st => (sentNext gas S.ctx to e st status).bind fun r => K r.1 r.2) ?_).mono
    fun code g' runs => runs.conv ?_ ?_
  · intro Γ₂ g₁ to e xs ys memx memy sub₂ below₂ le₁
    refine Sat.bind (Sat.freshVar' ?_)
    refine Sat.bind (oneWord_sat fun x hx => ?_)
    refine Sat.bind (oneWord_sat fun y hy => ?_)
    subst hx hy
    have le₂ := le₁.trans (le_fresh g₁)
    have reads : Reads (g₁.nextVar + 1) (statusWords g₁.nextVar status) := by
      cases status
      · exact fun _ m => by cases m
      · exact Reads.var (Nat.lt_succ_self _)
    refine Sat.bind ((ok (statusWords g₁.nextVar status) _ le₂ reads).mono fun rest g₃ runs => ?_)
    refine Sat.pure' fun bound s st m env heap world hold scope => ?_
    with_reducible refine run_sent world hold.1 ?_ ?_ fun v st' output after done w => ?_
    · rw [env.word rfl memx, setWidth_wordOf_address]
    · exact env.word rfl memy
    · refine runs v bound _ st' _ ?_ (heap.machine rfl) (w.machine rfl rfl rfl rfl rfl)
        (hold.2 _ done) scope
      refine Env.machine (m := m) ?_ rfl rfl
      cases status with
    | bubble =>
      refine Env.cons ?_ ((env.set below₂ (Nat.le_refl _) _).mono fun p mem => sub₂ p mem)
      exact (rep_flat (τ := Ty.unit) rfl () []).mpr rfl
    | flag =>
      simp only [statusWords, statusWord]
      exact (env.mono sub₂).fresh (fun p mem => below₂ p (sub₂ p mem)) rfl _
  · intro st hold u hu w hw
    refine ⟨hold.1 u hu w hw, ?_⟩
    intro r hr
    exact hold.2 r.1 r.2 (by simp only [run_transfer, hu, hw, Except.bind]; exact hr)
  · intro st _
    rw [run_transfer]
    cases t₁.eval S.ctx <;> cases a₁.eval S.ctx <;> rfl

/-- A compiled balance query reads the ether the account holds. -/
theorem balance_ok {Γ : Pairs Ty.denote Words} {a₁ : Expr Ty.denote .address}
    {a₂ : Expr Words .address} (ra : Expr.Related Γ a₁ a₂)
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ') (tail : Bool) :
    S.StmtOk (ι := ι) Γ' (.balance a₁) (.balance a₂) tail := by
  intro g use P K ready below ok
  simp only [stmt]
  refine (expr_ok ra Γ' sub g _ (fun x st => P (st.holds S.ctx.self x) st)
    (fun x st => K (st.holds S.ctx.self x) st) false ready below ?_).mono
    fun code g' runs => runs.conv ?_ ?_
  · intro ws g₁ le₁ reads
    refine Sat.forall (someOf .address) fun x => ?_
    refine Sat.bind (Sat.freshVar' ?_)
    refine Sat.bind (oneWord_sat fun e he => ?_)
    subst he
    have le₂ := le₁.trans (le_fresh g₁)
    refine Sat.bind ((ok [.var g₁.nextVar] _ le₂ (Reads.var (Nat.lt_succ_self _))).mono
      fun rest g₃ runs => Sat.pure' ?_)
    intro bound s st m env heap world hold scope
    have held : m.holds S.c.address ((e.eval S.c s.vars).setWidth 160) =
        wordOf .u256 (st.holds S.ctx.self x) := by
      rw [env.word rfl List.mem_cons_self, setWidth_wordOf_address, wordOf_u256,
        S.facts.address]
      simp only [Ir.Machine.holds, State.holds, State.account, world.balance]
      split
      · rfl
      · exact (S.models.balance _ _ world.others x (by assumption)).symm
    simp only [Ir.Code.run, held]
    refine runs (st.holds S.ctx.self x) bound _ st m ?_ heap world hold scope
    exact Env.fresh env.tail (below.mono le₁.vars) rfl _
  · intro st hold x hx
    exact hold.2 _ _ (by simp only [Stmt.run, hx, bind, Except.bind, pure, Except.pure])
  · intro st _
    simp only [Stmt.run]
    cases a₁.eval S.ctx <;> rfl

end Setting

end Omegyu.Compile.Sim
