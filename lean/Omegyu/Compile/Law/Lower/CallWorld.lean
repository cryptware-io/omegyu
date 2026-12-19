import Omegyu.Compile.Law.Lower.Effects

/-!
# Calls to other accounts, on the machine

`run_called` uses agreement for the evaluated method, target, value
and argument words in the state after payment. It propagates a failure's
data and reads a successful reply in the resulting state. A view call
preserves the initial state. Only a successful typed call needs a
reply size bound.

Replacing the credited world with a fresh world in a copy of
`Ir.Machine.pay` breaks `pay_codeSize`. Returning the zero value when
dynamic decoding fails breaks `received_empty`. Both controls pass.

On isolated copies `run_called` rejected the following changes to the
external premise. The unmodified control passed.

* Require payment from the target or ask the host instead of the target.
* Use the callee's state after a view or discard ordinary callback effects.
* Drop the typed reply size bound, ignore revert data or permit nonempty
  refusal data when the target has no code.
-/

namespace Omegyu.Compile.Sim

/-- What the source does once a call's target, ether and argument words are
known: the oracle's answer to the call, then the value it returned. -/
def callNext (gas : CallGas) (ctx : Context) (sig : Sig) (to : Address) (sent : U256) (ws : List U256)
    (s : State) : Except Failure (sig.result.denote × State) := do
  let made ← s.calling sig.view ctx.self ⟨to, sent, .method sig ws⟩ gas
  let (out, after) ← ctx.oracle.respond ⟨ctx.toEnv, gas⟩ ⟨to, sent, .method sig ws⟩ made
  let value ← received sig.result out
  return (value, if sig.view then s else after)

/-- A call statement computes its target, its ether and its arguments in
turn, then calls. -/
theorem run_call {ι : Operand} {gas : CallGas} (ctx : Context) (sig : Sig)
    (t : Expr Ty.denote .address) (e : Ether Ty.denote sig.mutability)
    (xs : Args Ty.denote sig.params) (s : State) :
    (Stmt.call (ι := ι) t sig e xs gas).run ctx s =
      (t.eval ctx).bind fun to => (e.eval ctx).bind fun sent =>
        (xs.encoded ctx).bind fun ws => callNext gas ctx sig to sent ws s := rfl

/-- The calls a state records are not on the machine. -/
theorem World.record {l : Layout} {used : Slot.Footprint} {st : State} {m : Ir.Machine}
    {owner : Address} {R : Models owner}
    (world : World l used R st m) (i : CallRecord) : World l used R (st.record i) m :=
  ⟨world.kept, world.canonical, world.balance, world.others, world.logs, world.nonce⟩

/-- Ether moves on the machine as in the source: both refuse, or the
machine after represents the state after. -/
theorem World.pay {l : Layout} {used : Slot.Footprint} {st : State} {m : Ir.Machine}
    {owner : Address} {R : Models owner}
    (world : World l used R st m) (to : Address) (amount : U256) :
    (∃ m' st', m.pay owner to amount = some m' ∧ st.pay owner to amount = .ok st' ∧
      World l used R st' m') ∨
      (m.pay owner to amount = none ∧ st.pay owner to amount = .error .refused) := by
  unfold Ir.Machine.pay State.pay
  by_cases zero : amount = 0
  · subst amount
    by_cases same : to = owner
    · exact .inl ⟨m, st, by simp [same], by simp, world⟩
    · have credited := R.credit _ _ to 0 same world.others
      have unchanged : (fun b => if b = to then
          { st.others b with balance := (st.others b).balance + 0 } else st.others b) =
            st.others := by
        funext b
        split <;> simp
      rw [unchanged] at credited
      exact .inl ⟨{ m with world := m.world.credit to 0 }, st, by simp [same], by simp,
        world.kept, world.canonical, world.balance, credited, world.logs,
        by simpa [Evm.World.credit, Evm.World.account, Std.TreeMap.getD_insert,
          Std.compare_eq_iff_eq, same] using world.nonce⟩
  simp only [zero, world.balance, ↓reduceIte]
  by_cases low : st.balance < amount
  · exact .inr ⟨by simp only [low, ↓reduceIte], by simp only [low, ↓reduceIte]⟩
  simp only [low, ↓reduceIte]
  by_cases same : to = owner
  · simp only [same, ↓reduceIte]
    exact .inl ⟨m, st, rfl, rfl, world⟩
  simp only [same, ↓reduceIte]
  exact .inl ⟨_, _, rfl, rfl, world.kept, world.canonical, rfl,
    R.credit _ _ to amount same world.others, world.logs,
    by simpa [Evm.World.credit, Evm.World.account, Std.TreeMap.getD_insert,
      Std.compare_eq_iff_eq, same] using world.nonce⟩

/-- Crediting ether cannot change the destination's code. -/
theorem pay_codeSize {m paid : Ir.Machine} {owner a : Address} {e : U256}
    (mp : m.pay owner a e = some paid) : paid.codeSize a = m.codeSize a := by
  unfold Ir.Machine.pay at mp
  split at mp
  · cases mp
  split at mp <;> cases mp
  · rfl
  simp [Ir.Machine.codeSize, Evm.World.credit, Evm.World.account]

/-- An address is its word cut back to 160 bits. -/
theorem setWidth_wordOf_address (a : Address) : (wordOf .address a).setWidth 160 = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [wordOf, Ty.encode, List.headD_cons, BitVec.toNat_setWidth]
  have := a.isLt
  omega

/-- The machine after a call that returned `ws`, from a machine `m`: the
callee's, with what it returned copied to memory from `0`, up to
`outSize` bytes, and `m`'s heap. -/
def answeredOn (m : Ir.Machine) (ws : List U256) (outSize : Nat) (after : Ir.Machine) :
    Ir.Machine :=
  { after with
    returned := wordBytes ws
    memory := m.memory.write 0 ((wordBytes ws).extract 0 (min outSize (wordBytes ws).size))
    heap := m.heap }

theorem Machine.called_eq (m : Ir.Machine) (c : Ir.Context) (spec : Ir.CallSpec) (to : Address)
    (v : U256) (input : ByteArray) :
    m.called c spec to v input =
      match if spec.kind.noTransfer then some m else m.pay c.address to v with
      | none => (false, .empty, m)
      | some paid =>
        match c.call spec to (if spec.kind.noTransfer then 0 else v) input paid with
        | .returned output after => (true, output, after)
        | .reverted output => (false, output, m) := rfl

/-- Empty return data cannot supply a nonempty result, including the
offset word required for every dynamic result. -/
theorem received_empty {τ : Ty} (nonzero : τ.size ≠ 0) : received τ [] = .error .refused := by
  unfold received
  cases dyn : τ.dynamic
  · simp [Ty.valid, Ne.symm nonzero]
  · have none : Values.decode [τ] [] = none := by
      cases h : Values.decode [τ] [] with
      | none => rfl
      | some vs =>
        obtain ⟨v, _⟩ := vs
        obtain ⟨rest, eq⟩ := Values.decode_sound h
        simp [Values.encode, Values.heads, dyn] at eq
    rw [none]
    rfl

theorem Final.error_data {β : Type} {ok : Ir.Outcome → β → State → Prop}
    {o : Ir.Outcome} {f f' : Failure} (result : Final ok o (.error f))
    (same : f.data = f'.data) : Final ok o (.error f') := by
  cases o <;> simpa only [Final, Ends, same] using result

namespace Setting

variable (S : Setting)

/-- The `call` instruction of a call statement, its input the bytes of the
request in scratch memory, ends as the source's call does, given that the
code after it does with what the call returned. -/
theorem run_called {gas : CallGas} {sig : Sig} {a : Address} {e : U256} {args : List U256} {st : State}
    {m : Ir.Machine} {s : Ir.Scope} {ok : Ir.Var} {to sent offset size : Ir.Expr} {outSize : Nat}
    {answered : Ir.Code} {K : sig.result.denote → State → Except Failure (S.β × State)}
    (world : World S.l S.used S.models st m)
    (covered : Interacts (World S.l S.used S.models) S.ctx S.c.toChildren
      (.call ⟨a, e, .method sig args⟩ gas) st)
    (target : (to.eval S.c s.vars).setWidth 160 = a) (value : sent.eval S.c s.vars = e)
    (still : sig.view = true → e = 0)
    (input : Codec.Available S.c s.vars m offset size (Request.method sig args).data)
    (out : outSize ≤ S.lo) (small : S.lo < 2 ^ 64)
    (guarded : sig.result.size = 0 → BitVec.ofNat 256 (m.codeSize a) ≠ 0)
    (ans : ∀ (ws : List U256) st' after, 32 * ws.length < 2 ^ 64 →
      (∀ v, received sig.result ws = .ok v →
        callNext gas S.ctx sig a e args st = .ok (v, if sig.view then st else st')) →
      World S.l S.used S.models (if sig.view then st else st') (answeredOn m ws outSize after) →
      Final S.ok
        (answered.run S.c { s with vars := s.vars.set ok 1 } (answeredOn m ws outSize after))
        ((received sig.result ws).bind fun v => K v (if sig.view then st else st'))) :
    Final S.ok ((Ir.Code.call ok ⟨.ofView sig.view, gas⟩ to sent offset size (lit 0)
      (lit outSize) (.branch (.var ok) answered .bubble)).run S.c s m)
      ((callNext gas S.ctx sig a e args st).bind fun r => K r.1 r.2) := by
  have copied : ∀ output : ByteArray,
      Ir.Cells.hit S.c.cells 0 (output.extract 0 (min outSize output.size)).size = false :=
    fun output => Ir.Cells.hit_below S.guard (by simp only [ByteArray.size_extract]; omega)
  have n0 : (BitVec.ofNat 256 0).toNat = 0 := rfl
  have nout : (BitVec.ofNat 256 outSize).toNat = outSize := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have self : S.c.address = S.ctx.self := S.facts.address
  simp only [Ir.Code.run, lit, Ir.Expr.eval, n0, nout, input.1, Bool.false_eq_true,
    ↓reduceIte, input.2, target, value, Machine.called_eq, self]
  simp only [callNext, State.calling]
  have done : ∀ (ws : List U256) (st' : State) (after : Ir.Machine),
      32 * ws.length < 2 ^ 64 →
      (∀ v, received sig.result ws = .ok v →
        callNext gas S.ctx sig a e args st = .ok (v, if sig.view then st else st')) →
      World S.l S.used S.models (if sig.view then st else st') after →
      Final S.ok
        (if Ir.Cells.hit S.c.cells 0
            ((wordBytes ws).extract 0 (min outSize (wordBytes ws).size)).size = true then
          Ir.Outcome.touched
        else if s.vars.set ok (Ir.ofBool true) ok ≠ 0 then
          Ir.Code.run S.c answered { s with vars := s.vars.set ok (Ir.ofBool true) }
            { after with
              memory :=
                m.memory.write 0 ((wordBytes ws).extract 0 (min outSize (wordBytes ws).size)),
              heap := m.heap, returned := wordBytes ws }
        else Ir.Outcome.reverted (wordBytes ws))
        (((received sig.result ws).bind fun v => .ok (v, if sig.view then st else st')).bind
          fun r => K r.1 r.2) := by
    intro ws st' after few made w
    have := ans ws st' after few made (w.machine rfl rfl rfl rfl rfl)
    have one : (1 : U256) ≠ 0 := by decide
    simp only [copied, Bool.false_eq_true, ↓reduceIte, Ir.Vars.set, Ir.ofBool, ne_eq, one,
      not_false_eq_true]
    cases hr : received sig.result ws <;> simp only [hr, Except.bind] at this ⊢ <;> exact this
  have failed : ∀ (data : ByteArray) (after : Ir.Machine) (f : Failure), data = f.data →
      Final S.ok
        (if Ir.Cells.hit S.c.cells 0 (data.extract 0 (min outSize data.size)).size = true then
          Ir.Outcome.touched
        else if s.vars.set ok (Ir.ofBool false) ok ≠ 0 then
          Ir.Code.run S.c answered { s with vars := s.vars.set ok (Ir.ofBool false) }
            { after with
              memory := m.memory.write 0 (data.extract 0 (min outSize data.size)),
              heap := m.heap, returned := data }
        else Ir.Outcome.reverted data)
        (Except.error f) := by
    intro data after f same
    simp only [copied, Bool.false_eq_true, ↓reduceIte, Ir.Vars.set, Ir.ofBool, ne_eq,
      not_true_eq_false]
    exact .inr same
  have missing (nonzero : sig.result.size ≠ 0) (st' : State) (after : Ir.Machine)
      (w : World S.l S.used S.models (if sig.view then st else st') after)
      (f : Failure) (data : f.data = .empty) :
      Final S.ok (answered.run S.c { s with vars := s.vars.set ok 1 }
        { after with memory := m.memory, heap := m.heap, returned := .empty }) (.error f) := by
    have result := ans [] st' after (by decide)
      (fun v hv => by rw [received_empty nonzero] at hv; cases hv) (w.machine rfl rfl rfl rfl rfl)
    simp only [answeredOn, show wordBytes [] = .empty from rfl, ByteArray.size_empty, Nat.min_zero,
      show ByteArray.empty.extract 0 0 = .empty from rfl, Ir.Memory.write_empty,
      received_empty nonzero, Except.bind] at result
    exact result.error_data data.symm
  cases view : sig.view
  · -- A call that may change state moves its ether first.
    simp only [Ir.CallKind.ofView, Ir.CallKind.noTransfer, Bool.false_eq_true, ↓reduceIte]
    rcases (world.record (.call ⟨a, e, .method sig args⟩ gas)).pay a e with
      ⟨paid, made, mp, sp, w⟩ | ⟨mp, sp⟩
    · simp only [mp, sp, bind, Except.bind]
      have agree := covered made (by
        simp only [mode, Ir.CallKind.ofView, view, Bool.false_eq_true, ↓reduceIte,
          Ir.CallKind.noTransfer, State.calling]
        exact sp)
      by_cases absent : paid.codeSize a = 0 ∧ S.ctx.tx.precompiles a = none
      · obtain ⟨f, ho, data⟩ := agree.noCode paid w (by simp [MissingCode, absent.1, absent.2])
        rcases S.empty ⟨.ordinary, gas⟩ a e (Request.method sig args).data paid absent.1 absent.2 with hc | hc
        · have one : (1 : U256) ≠ 0 := by decide
          simp only [hc, ho, Ir.Cells.hit_zero, Bool.false_eq_true, ↓reduceIte,
            Ir.Vars.set, Ir.ofBool, ne_eq, one, not_false_eq_true, ByteArray.size_empty,
            Nat.min_zero, show ByteArray.empty.extract 0 0 = .empty from rfl, Ir.Memory.write_empty]
          have nonzero : sig.result.size ≠ 0 := fun h => guarded h (by
            rw [← pay_codeSize mp, absent.1]; rfl)
          exact missing nonzero made paid (by rw [view]; exact w) f data
        · simp only [hc, ho]
          exact failed .empty m f data.symm
      have answers := agree.respond .ordinary paid w
        (congrArg Ir.CallKind.ofView view) (by
          simp only [MissingCode]
          split
          · rw [pay_codeSize mp]; exact guarded (by assumption)
          · exact absent)
      cases hc : S.c.call ⟨.ordinary, gas⟩ a e (Request.method sig args).data paid with
      | returned output after =>
        cases ho : S.ctx.oracle.respond ⟨S.ctx.toEnv, gas⟩ ⟨a, e, .method sig args⟩ made with
        | ok r =>
          obtain ⟨ws, st'⟩ := r
          simp only [hc, ho] at answers
          obtain ⟨⟨rfl, few⟩, w'⟩ := answers
          have := done ws st' after few (fun v hv => by
            simp only [callNext, State.calling, view, Bool.false_eq_true, ↓reduceIte, sp, ho, hv,
              bind, Except.bind, pure, Except.pure]) (by rw [view]; exact w')
          simp only [view, Bool.false_eq_true, ↓reduceIte, Except.bind] at this
          simp only [pure, Except.pure]
          exact this
        | error f => simp only [hc, ho] at answers
      | reverted data =>
        cases ho : S.ctx.oracle.respond ⟨S.ctx.toEnv, gas⟩ ⟨a, e, .method sig args⟩ made with
        | ok r => simp only [hc, ho] at answers
        | error f =>
          simp only [hc, ho] at answers
          simp only
          exact failed data m f answers
    · simp only [mp, sp, bind, Except.bind]
      exact failed .empty m .refused rfl
  · -- A static call sends nothing and keeps the state.
    have zero := still view
    subst zero
    simp only [Ir.CallKind.ofView, Ir.CallKind.noTransfer, ↓reduceIte, bind, Except.bind]
    have agree := covered st (by
      simp [mode, Ir.CallKind.ofView, view, Ir.CallKind.noTransfer, State.calling])
    by_cases absent : m.codeSize a = 0 ∧ S.ctx.tx.precompiles a = none
    · obtain ⟨f, ho, data⟩ := agree.noCode m world (by simp [MissingCode, absent.1, absent.2])
      rcases S.empty ⟨.static, gas⟩ a 0 (Request.method sig args).data m absent.1 absent.2 with hc | hc
      · have one : (1 : U256) ≠ 0 := by decide
        simp only [hc, ho, Ir.Cells.hit_zero, Bool.false_eq_true, ↓reduceIte,
          Ir.Vars.set, Ir.ofBool, ne_eq, one, not_false_eq_true, ByteArray.size_empty,
          Nat.min_zero, show ByteArray.empty.extract 0 0 = .empty from rfl, Ir.Memory.write_empty]
        have nonzero : sig.result.size ≠ 0 := fun h => guarded h (by rw [absent.1]; rfl)
        exact missing nonzero st m (by rw [view]; exact world) f data
      · simp only [hc, ho]
        exact failed .empty m f data.symm
    have answers := agree.respond .static m world
      (congrArg Ir.CallKind.ofView view) (by
        simp only [MissingCode]
        split
        · exact guarded (by assumption)
        · exact absent)
    cases hc : S.c.call ⟨.static, gas⟩ a 0 (Request.method sig args).data m with
    | returned output after =>
      cases ho : S.ctx.oracle.respond ⟨S.ctx.toEnv, gas⟩ ⟨a, 0, .method sig args⟩ st with
      | ok r =>
        obtain ⟨ws, st'⟩ := r
        simp only [hc, ho] at answers
        obtain ⟨⟨rfl, few⟩, kept⟩ := answers
        have := done ws st' after few (fun v hv => by
          simp only [callNext, State.calling, view, ↓reduceIte, ho, hv, bind, Except.bind, pure,
            Except.pure]) (by rw [view]; exact kept)
        simp only [view, ↓reduceIte, Except.bind] at this
        simp only [pure, Except.pure]
        exact this
      | error f => simp only [hc, ho] at answers
    | reverted data =>
      cases ho : S.ctx.oracle.respond ⟨S.ctx.toEnv, gas⟩ ⟨a, 0, .method sig args⟩ st with
      | ok r => simp only [hc, ho] at answers
      | error f =>
        simp only [hc, ho] at answers
        simp only
        exact failed data m f answers

end Setting

end Omegyu.Compile.Sim
