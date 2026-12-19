import Omegyu.Compile.Law.Lower.CallEther
import Omegyu.Compile.Law.Lower.Effects

/-!
# Low-level calls

The raw call consumes exactly the bytes behind the length word. It
observes the success flag and the world after success. On either payment
failure or callee failure it continues in the original world.

Isolated copies with the original proofs rejected these changes. The
unchanged controls passed.

| Change | Rejected by |
|---|---|
| Keep the payment when the callee reverts | `raw_called` |
| Drop the callee's effects on success | `raw_called` |
| Use length zero or STATICCALL for an ordinary call | `rawCall_ok` |
| Start input at the length word or always return true | `flagCall_sat` |
| Lower delegation as CALL | `delegateCall_ok` |
| Ignore delegated writes or report success on revert | `delegate_called` |
-/

namespace Omegyu.Compile.Sim.Setting

open LowerM

variable {S : Setting} {ι : Operand}

/-- Payment and dispatch agree with the source even when the reply is
not ABI data. No reply bytes are copied back into the caller's memory. -/
theorem raw_called {gas : CallGas} {st : State} {m : Ir.Machine} (world : World S.l S.used S.models st m)
    (a : Address) (e : U256) (data : List UInt8)
    (covered : Interacts (World S.l S.used S.models) S.ctx S.c.toChildren (.call ⟨a, e, .raw data⟩ gas) st) :
    let result := Stmt.rawResult ⟨S.ctx.toEnv, gas⟩ S.ctx.oracle st (a, e, data, ())
    ∃ output after, m.called S.c ⟨.ordinary, gas⟩ a e ⟨data.toArray⟩ = (result.1, output, after) ∧
      World S.l S.used S.models result.2 after := by
  have self : S.c.address = S.ctx.self := S.facts.address
  simp only [Machine.called_eq, Ir.CallKind.noTransfer, self, Stmt.rawResult, State.calling, Bool.false_eq_true,
    ↓reduceIte]
  rcases (world.record (.call ⟨a, e, .raw data⟩ gas)).pay a e with
    ⟨paid, made, mp, sp, w⟩ | ⟨mp, sp⟩
  · simp only [mp, sp]
    have answers := (covered made sp).respond .ordinary paid w rfl
      (by simp [MissingCode])
    cases hc : S.c.call ⟨.ordinary, gas⟩ a e ⟨data.toArray⟩ paid with
    | returned output after =>
      cases ho : S.ctx.oracle.respond ⟨S.ctx.toEnv, gas⟩ ⟨a, e, .raw data⟩ made with
      | ok result =>
        simp only [Request.data, hc, ho] at answers
        exact ⟨output, after, rfl, answers.2⟩
      | error f => simp only [Request.data, hc, ho] at answers
    | reverted output =>
      cases ho : S.ctx.oracle.respond ⟨S.ctx.toEnv, gas⟩ ⟨a, e, .raw data⟩ made with
      | ok result => simp only [Request.data, hc, ho] at answers
      | error f => exact ⟨output, m, rfl, world⟩
  · simp only [mp, sp]
    exact ⟨.empty, m, rfl, world⟩

/-- The source assumes compatibility at this delegated call. The IR
sends no payment, rolls back a failure and keeps the entire resulting
state on success, including writes in the caller's account. -/
theorem delegate_called {gas : CallGas} {st : State} {m : Ir.Machine} (world : World S.l S.used S.models st m)
    (a : Address) (data : List UInt8)
    (covered : Delegates (World S.l S.used S.models) S.ctx S.c.call a data st gas) :
    let result := Stmt.delegateResult ⟨S.ctx.toEnv, gas⟩ S.ctx.oracle st (a, data, ())
    ∃ output after, m.called S.c ⟨.delegate, gas⟩ a 0 ⟨data.toArray⟩ = (result.1, output, after) ∧
      World S.l S.used S.models result.2 after := by
  have agree := covered m world
  simp only [Machine.called_eq, Ir.CallKind.noTransfer, ↓reduceIte, Stmt.delegateResult]
  cases hc : S.c.call ⟨.delegate, gas⟩ a 0 ⟨data.toArray⟩ m <;>
    cases ho : S.ctx.oracle.delegate ⟨S.ctx.toEnv, gas⟩ a data (st.record (.delegate a data gas)) <;>
    simp only [hc, ho] at agree
  · exact ⟨_, _, rfl, agree⟩
  · exact ⟨_, _, rfl, world⟩

/-- Reading calldata and storing the flag is independent of the call
convention. Only the answer and its state relation depend on it. -/
theorem flagCall_sat {gas : CallGas} {Γ' Γ'' : Pairs Ty.denote Words} {g g₁ : Lowering} {use : Use}
    {P : Bool → State → Prop} {K : Bool → State → Except Failure (S.β × State)}
    (ok : S.UseOk (τ := .bool) Γ' g use P K)
    (sub' : ∀ p ∈ Γ', p ∈ Γ'') (le₁ : g.Le g₁) (below₁ : Below Γ'' g₁.nextVar)
    {kind : Ir.CallKind} {to sent : Ir.Expr} {inputs : List Ir.Expr} {a : Address}
    {data : List UInt8} (mt : ⟨.address, a, [to]⟩ ∈ Γ'') (md : ⟨.bytes, data, inputs⟩ ∈ Γ'')
    (e : U256) (amount : ∀ ρ m, Env S.c Γ'' ρ m S.floor → sent.eval S.c ρ = e)
    (result : State → Bool × State) {pre : State → Prop}
    (agree : ∀ st m, World S.l S.used S.models st m → pre st →
      ∃ output after, m.called S.c ⟨kind, gas⟩ a e ⟨data.toArray⟩ = ((result st).1, output, after) ∧
        World S.l S.used S.models (result st).2 after)
    (post : ∀ st, pre st → P (result st).1 (result st).2) :
    Sat (flagCall gas kind to sent inputs use) g₁ fun code g' =>
      S.Runs Γ'' g'.scratch code pre (fun st => K (result st).1 (result st).2) := by
  unfold flagCall
  refine Sat.bind (oneWord_sat fun p hd => ?_)
  subst hd
  refine Sat.bind (Sat.freshVar_le fun g₂ le₂ _ =>
    Sat.bind (Sat.freshVar_le fun g₃ le₃ next₃ =>
      Sat.bind ((ok [.var g₂.nextVar] g₃ ((le₁.trans le₂).trans le₃)
        (Reads.var (by rw [next₃]; exact Nat.lt_succ_self _))).mono
          fun code _ runs => Sat.pure' ?_)))
  intro bound s st m env heap world hold active
  have ptr : Rep S.c s.vars m S.floor .bytes data [p] := env _ md
  obtain ⟨addr, eq, text⟩ := ptr
  have atP : p.eval S.c s.vars = addr := (List.cons.inj eq).1
  have clear := fun cl h => Nat.le_trans (S.cells_le_floor cl h) text.1
  have clear' := fun cl h => Nat.le_trans (clear cl h) (Nat.le_add_right _ 32)
  let w := m.memory.loadWord addr.toNat
  have atP' := Codec.Stable.eval (c := S.c) (below₁ _ md) addr s m g₁.nextVar w
    (Nat.le_refl _) atP
  have offset : ((plus p 32).eval S.c (s.vars.set g₁.nextVar w)).toNat = addr.toNat + 32 := by
    rw [Codec.eval_plus, atP', BitVec.toNat_add, Codec.toNat_lit (by decide)]
    have top := text.2.1
    exact Nat.mod_eq_of_lt (by have := heap.high; omega)
  have size : (Ir.Expr.var g₁.nextVar).eval S.c (s.vars.set g₁.nextVar w) = w := by
    simp [Ir.Expr.eval, Ir.Vars.set]
  have env' := env.set below₁ (Nat.le_refl _) w
  have target := (env'.word rfl mt)
  have sentEq := amount _ _ env'
  obtain ⟨output, after, called, related⟩ := agree st m world hold
  have empty : output.extract 0 (min 0 output.size) = .empty := by
    apply ByteArray.ext; simp
  have n0 : (BitVec.ofNat 256 0).toNat = 0 := rfl
  simp only [Ir.Code.run, atP, hit_above clear, offset, size, hit_above clear',
    Bool.false_eq_true, ↓reduceIte, target, sentEq, setWidth_wordOf_address,
    w, Text.read text, called]
  simp only [lit, Ir.Expr.eval, n0, empty, ByteArray.size_empty, Bool.false_eq_true, ↓reduceIte,
    Ir.Cells.hit_zero, Ir.Memory.write_empty]
  refine runs _ bound _ _ _ ?_ (heap.machine rfl) (related.machine rfl rfl rfl rfl rfl)
    (post st hold) active
  refine Env.machine (m := m) ?_ rfl rfl
  rw [← wordOf_bool]
  exact (env'.mono sub').fresh (fun p mem => below₁.mono le₂.vars p (sub' p mem)) rfl _

/-- Argument failures propagate. Once the arguments are known the
continuation receives the call flag, including on failure. -/
theorem rawCall_ok {gas : CallGas} {Γ : Pairs Ty.denote Words} {xs₁ : Args Ty.denote [.address, .u256, .bytes]}
    {xs₂ : Args Words [.address, .u256, .bytes]} (rel : Args.Related Γ xs₁ xs₂)
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ') (tail : Bool) :
    S.StmtOk (ι := ι) Γ' (.rawCall xs₁ gas) (.rawCall xs₂ gas) tail := by
  intro g use P K ready below ok
  simp only [stmt]
  refine (args_sat rel Γ' sub g _
    (fun vs st => let r := Stmt.rawResult ⟨S.ctx.toEnv, gas⟩ S.ctx.oracle st vs;
      Interacts (World S.l S.used S.models) S.ctx S.c.toChildren
        (.call ⟨vs.1, vs.2.1, .raw vs.2.2.1⟩ gas) st ∧ P r.1 r.2)
    (fun vs st => let r := Stmt.rawResult ⟨S.ctx.toEnv, gas⟩ S.ctx.oracle st vs; K r.1 r.2)
    ready below ?_).mono fun code g' runs => runs.conv ?_ ?_
  · intro Γ'' each vs g₁ sub' le₁ below₁ each'
    cases each'
    rename_i ts _ a mt _ rest
    cases rest
    rename_i amounts _ e ma _ rest
    cases rest
    rename_i inputs _ data md _ rest
    cases rest
    dsimp only
    refine Sat.bind (oneWord_sat fun to ht => ?_)
    refine Sat.bind (oneWord_sat fun sent ha => ?_)
    subst ht ha
    exact flagCall_sat ok sub' le₁ below₁ mt md e (fun _ _ env => env.word rfl ma)
      (fun st => Stmt.rawResult ⟨S.ctx.toEnv, gas⟩ S.ctx.oracle st (a, e, data, ()))
      (fun _ _ world hold => raw_called world a e data hold.2.1) (fun _ hold => hold.2.2)
  · intro st hold vs hvs
    obtain ⟨to, sent, data, _⟩ := vs
    refine ⟨hold.1 to sent data hvs, hold.2 _ _ ?_⟩
    rw [Stmt.run, hvs]
    rfl
  · intro st _
    rw [Stmt.run]
    cases xs₁.values S.ctx <;> rfl

/-- The compatibility premise is needed only after both arguments succeed. -/
theorem delegateCall_ok {gas : CallGas} {Γ : Pairs Ty.denote Words} {xs₁ : Args Ty.denote [.address, .bytes]}
    {xs₂ : Args Words [.address, .bytes]} (rel : Args.Related Γ xs₁ xs₂)
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ') (tail : Bool) :
    S.StmtOk (ι := ι) Γ' (.delegateCall xs₁ gas) (.delegateCall xs₂ gas) tail := by
  intro g use P K ready below ok
  simp only [stmt]
  refine (args_sat rel Γ' sub g _
    (fun vs st => let r := Stmt.delegateResult ⟨S.ctx.toEnv, gas⟩ S.ctx.oracle st vs;
      Delegates (World S.l S.used S.models) S.ctx S.c.call vs.1 vs.2.1 st gas ∧ P r.1 r.2)
    (fun vs st => let r := Stmt.delegateResult ⟨S.ctx.toEnv, gas⟩ S.ctx.oracle st vs; K r.1 r.2)
    ready below ?_).mono fun code g' runs => runs.conv ?_ ?_
  · intro Γ'' each vs g₁ sub' le₁ below₁ each'
    cases each'
    rename_i ts _ a mt _ rest
    cases rest
    rename_i inputs _ data md _ rest
    cases rest
    dsimp only
    refine Sat.bind (oneWord_sat fun to ht => ?_)
    subst ht
    exact flagCall_sat ok sub' le₁ below₁ mt md 0 (fun _ _ _ => rfl)
      (fun st => Stmt.delegateResult ⟨S.ctx.toEnv, gas⟩ S.ctx.oracle st (a, data, ()))
      (fun _ _ world hold => delegate_called world a data hold.2.1)
      (fun _ hold => hold.2.2)
  · intro st hold vs hvs
    obtain ⟨to, data, _⟩ := vs
    refine ⟨hold.1 to data hvs, hold.2 _ _ ?_⟩
    rw [Stmt.run, hvs]
    rfl
  · intro st _
    rw [Stmt.run]
    cases xs₁.values S.ctx <;> rfl

end Omegyu.Compile.Sim.Setting
