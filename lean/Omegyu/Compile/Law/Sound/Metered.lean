import Omegyu.Compile.Resources.Prague

/-!
# From a funded transaction to the DSL

The execution used in the proof is the frame recovered from the receipt.
No proof obligation mentions a reference fuel or assumes survival of the
caller. Child behavior is a premise only at reached external boundaries.
-/

namespace Omegyu.Compile

open Evm.Gas Resources

variable {c : Contract} {p : Compiled} {t : Envelope} {b : Evm.Block}
  {w : Evm.World} {addr : Address} {words : List U256}
  {oracle : Evm.Gas.Oracle .prague} {replies : Stack.Replies oracle}
  {r : Receipt t} {fuel : Nat} {rule : Rule}

/-- The loaded transaction message. The execution proof checks the
actual bytes and the actual initial transfer at this address. -/
def Compiled.message (p : Compiled) (t : Envelope) (addr : Address) (words : List U256) :
    Evm.Message :=
  t.message addr (p.runtime ++ wordBytes words)

theorem Installed.reference_of_live (installed : Installed c p addr words w)
    (sent : t.to = some addr) (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact oracle t b w = .ok r) (selected : rule.route.Selects t.data)
    {a : Estimate} (found : (inspector c p replies).infer fuel rule.route = some a)
    (live : Evm.Fork.failed r.answer.result = false)
    (children : a.invokes → Replay.Children oracle w 0 (t.budget .prague) (t.warm b w addr)
      (.enter b (p.message t addr words) r.entered)) :
    ∃ n, Evm.execute n b (p.message t addr words) r.entered .unbounded =
      Replay.result r.entered r.answer.result := by
  obtain ⟨v, rfl⟩ := installed.typed
  let msg := p.message t addr (c.ctorResult.encode v)
  have code : msg.code = p.runtime ++ wordBytes (c.ctorResult.encode v) := by
    simp [msg, Compiled.message, Envelope.message, sent]
  have data : msg.data = t.data := by simp [msg, Compiled.message, Envelope.message, sent]
  have nonempty : msg.code.size ≠ 0 := by
    rw [code, ByteArray.size_append]
    have := p.nonempty
    omega
  obtain ⟨_, actual, ran, _, eq⟩ := installed.frame sent ordinary billed
  have same := congrArg (fun x : (n : Nat) × Exit n => Evm.Fork.failed x.2) eq
  have accepted : Evm.Fork.failed actual.result = false := same.trans live
  let model := inspector c p replies
  have entry := model.entry rule.route v b msg r.entered w (t.warm b w addr) 0
    code rfl (data.symm ▸ selected)
  obtain ⟨n, run⟩ := Replay.restores model.toAnalysis
    (fun h ok => Stack.checked_local (image := Stack.image p.runtime) (replies := replies) h ok)
    entry found children (.refl _) .start ran accepted
  refine ⟨n, ?_⟩
  change Evm.execute n b msg r.entered .unbounded = _
  rw [Evm.execute, ite_eq_right nonempty]
  exact run.trans (congrArg (fun x : (n : Nat) × Exit n => Replay.result r.entered x.2) eq)

theorem Installed.reference (installed : Installed c p addr words w)
    (sent : t.to = some addr) (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact oracle t b w = .ok r) (selected : rule.route.Selects t.data)
    {a : Estimate} (found : (inspector c p replies).infer fuel rule.route = some a)
    (fits : a.Fits rule.budget) (enough : rule.budget.gas.eval r.otherGas ≤ t.budget .prague)
    (children : a.invokes → Replay.Children oracle w 0 (t.budget .prague) (t.warm b w addr)
      (.enter b (p.message t addr words) r.entered)) :
    ∃ n, Evm.execute n b (p.message t addr words) r.entered .unbounded =
      Replay.result r.entered r.answer.result := by
  exact installed.reference_of_live (rule := rule) sent ordinary billed selected found
    (installed.funded sent ordinary billed selected found fits enough) children

/-- Agreement before and after transaction settlement. Refunds, fees,
account deletion and transient cleanup are applied to the represented
world on success and the pre-transfer world on revert. -/
def Settled (c : Contract) (used : Slot.Footprint) {owner : Address}
    (R : Sim.Models owner) (r : Receipt t) : Except Failure (ByteArray × State) → Prop
  | .ok (data, state) => ∃ after j,
      r.answer.result = .returned data after j ∧ Represents c used R state after ∧
      r.settled = r.finalize after
  | .error failure => r.answer.result = .reverted failure.data ∧ r.settled = r.finalize r.rollback

theorem Matches.settled {used : Slot.Footprint} {owner : Address} {R : Sim.Models owner}
    {source : Except Failure (ByteArray × State)} (sent : t.to = some addr)
    (live : Evm.Fork.failed r.answer.result = false)
    (agrees : Matches c used R r.entered source (Replay.result r.entered r.answer.result)) :
    Settled c used R r source := by
  obtain ⟨funds, ⟨left, exit, ledger⟩, block, target, rollback⟩ := r
  cases exit <;> try contradiction
  all_goals
    cases source <;> simp only [Replay.result, Exit.visible, Exit.world, Matches] at agrees
  all_goals first
    | contradiction
    | exact ⟨_, _, by rw [agrees.1], agrees.2, by simp [Receipt.settled, sent]⟩
    | exact ⟨by rw [agrees.1], rfl⟩

/-- Source assumptions concern the input and its interpretation.
Allocation safety is checked when certifying the build. -/
structure CallPremises (c : Contract) (used : Slot.Footprint)
    (ctx : Context) (R : Sim.Models ctx.self) (st : State) (b : Evm.Block)
    (msg : Evm.Message) (start : Evm.World) (depth : Nat := 0) : Prop where
  separates : Hash.Separates keccakWords used c.layout
  facts : Fits ctx b msg
  represents : Represents c used R st start
  covered : c.Covered used ctx R (machineChildren b msg depth) msg.data st

variable {used : Slot.Footprint} {ctx : Context} {R : Sim.Models ctx.self} {st : State}

/-- The measured exit agrees with the DSL, including each return or
revert byte. A successful call produces a world representing storage,
balances and events. A revert rolls back the initial transfer too. -/
theorem Installed.metered_of_live (installed : Installed c p addr words w)
    (sent : t.to = some addr) (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact oracle t b w = .ok r)
    (selected : rule.route.Selects t.data)
    {a : Estimate} (found : (inspector c p replies).infer fuel rule.route = some a)
    (live : Evm.Fork.failed r.answer.result = false)
    (capacity : Capacity.Adequate c p rule.route)
    (source : CallPremises c used { ctx with immutables := words } R st b
      (p.message t addr words) r.entered)
    (children : a.invokes → Replay.Children oracle w 0 (t.budget .prague) (t.warm b w addr)
      (.enter b (p.message t addr words) r.entered)) :
    Settled c used R r (c.call { ctx with immutables := words } t.data st) := by
  obtain ⟨n, replay⟩ := installed.reference_of_live sent ordinary billed selected found live children
  let msg := p.message t addr words
  have code : msg.code = p.runtime ++ wordBytes words := by
    simp [msg, Compiled.message, Envelope.message, sent]
  have data : msg.data = t.data := by simp [msg, Compiled.message, Envelope.message, sent]
  obtain ⟨share, compiled⟩ := installed.compiled
  have proof := Compile.call_sound compiled source.separates (ctx := { ctx with immutables := words })
    (msg := msg) code installed.typed source.facts source.represents (by rw [data]; exact Evm.Fork.data_size billed) source.covered
    n .unbounded
  change Evm.execute n b msg r.entered .unbounded = _ at replay
  rw [replay, data] at proof
  have room : ∀ d, CallLimit c p b msg r.entered d → ¬d.Exceeds :=
    fun _ => capacity (fun _ => rfl) (data.symm ▸ selected)
  exact Matches.settled sent live (proof.of_fits (Replay.result_live ..) room)

/-- The uniform inspector budget is one way to establish liveness. -/
theorem Installed.metered (installed : Installed c p addr words w)
    (sent : t.to = some addr) (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact oracle t b w = .ok r)
    (selected : rule.route.Selects t.data)
    {a : Estimate} (found : (inspector c p replies).infer fuel rule.route = some a)
    (fits : a.Fits rule.budget) (enough : rule.budget.gas.eval r.otherGas ≤ t.budget .prague)
    (capacity : Capacity.Adequate c p rule.route)
    (source : CallPremises c used { ctx with immutables := words } R st b
      (p.message t addr words) r.entered)
    (children : a.invokes → Replay.Children oracle w 0 (t.budget .prague) (t.warm b w addr)
      (.enter b (p.message t addr words) r.entered)) :
    Settled c used R r (c.call { ctx with immutables := words } t.data st) := by
  exact installed.metered_of_live (rule := rule) sent ordinary billed selected found
    (installed.funded sent ordinary billed selected found fits enough) capacity source children

/-- Every billed input to a certified build gets the semantic theorem
and the declared gas and space limits from one successful compilation.
There is no reference interpreter fuel or caller survival assumption. -/
theorem Checked.call_sound {plan : c.ResourcePlan} {share : Bool}
    (build : Checked plan replies fuel share)
    (typed : ∃ v : c.ctorResult.denote, words = c.ctorResult.encode v)
    (code : w.CodeAt addr (build.program.runtime ++ wordBytes words))
    (sent : t.to = some addr) (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact oracle t b w = .ok r)
    (enough : (plan.ruleFor t.data).val.budget.gas.eval r.otherGas ≤ t.budget .prague)
    (source : CallPremises c used { ctx with immutables := words } R st b
      (build.program.message t addr words) r.entered)
    (children : ((inspector c build.program replies).infer fuel (plan.ruleFor t.data).val.route).any Estimate.invokes →
      Replay.Children oracle w 0 (t.budget .prague) (t.warm b w addr)
        (.enter b (build.program.message t addr words) r.entered)) :
    Settled c used R r (c.call { ctx with immutables := words } t.data st) ∧
    (plan.ruleFor t.data).val.budget.Holds 0 r.events ∧
    r.gasUsed ≤ r.ceiling (plan.ruleFor t.data).val.budget := by
  have listed := (plan.ruleFor t.data).property.1
  have selected := plan.billed billed
  have installed : Installed c build.program addr words w := ⟨⟨share, build.compiled⟩, typed, code⟩
  obtain ⟨_, found, fits⟩ := build.report.estimate _ listed
  rw [found] at children
  have spent := installed.ensures sent ordinary billed selected (build.verified _ listed)
  have bound := (r.budget spent).1
  exact ⟨installed.metered sent ordinary billed selected found fits enough
    (build.capacity _ listed) source children,
    spent, bound⟩

end Omegyu.Compile
