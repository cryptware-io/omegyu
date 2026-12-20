import Omegyu.Compile.Law.Sound.Direct

/-!
# Raw reads and delegation

A delegate enters the host's storage without a transfer. A raw static
read enters the target's account and preserves the caller's state on
both branches. A registered endpoint cannot be treated as a foreign
provider when one of these requirements fails.
-/

namespace Omegyu.Compile.Network.Invocation

variable {calls : Calls} {net : Network calls} {used : Domain}
  {x : Invocation calls} {e : Endpoint calls} {s : State} {w : World} {n : Nat} {static : Bool}
  {target : Address} {gas : CallGas} {input : List UInt8} {next : Continuation calls}

def Send.delegate (target : Address) (input : List UInt8) (gas : CallGas) : Send :=
  ⟨⟨.delegate, gas⟩, target, 0, ⟨input.toArray⟩⟩

def delegated (x : Invocation calls) (e : Endpoint calls) (inner : Oracle) : Context :=
  { x.ctx.toEnv with immutables := e.words, oracle := inner }

theorem Binding.delegate (link : x.Binding s target e w n static) (input : List UInt8) (gas : CallGas) :
    x.oracle.delegate ⟨x.ctx.toEnv, gas⟩ target input s =
      (e.contract.call (x.delegated e (w.oracle n static)) ⟨input.toArray⟩ s static).map Prod.snd := by
  rw [link.oracle]
  simp only [World.oracle, World.child, Option.map, Option.or, World.run, ctx, link.lookup, link.words, Contract.respond, Contract.call]
  cases h : e.contract.dispatch (x.delegated e (w.oracle n static)) ⟨input.toArray⟩ s static
    <;> simp [delegated, ctx] at h ⊢ <;> rw [h] <;> rfl

def Delegate (net : Network calls) (used : Domain)
    (next : Continuation calls) (x : Invocation calls) (target : Address)
    (input : List UInt8) (gas : CallGas) (s : State) (e : Endpoint calls) : Prop :=
  let entry := s.record (.delegate target input gas)
  ∃ w n static, x.Binding entry target e w n static ∧
    x.Runs net used next entry (.delegate target input gas) e (w.oracle n static) entry

theorem Delegate.agrees (h : x.Delegate net used next target input gas s e)
    (host : x.Hosted net used) (ih : x.Sound net used next) :
    Sim.Delegates (x.Rel net used) x.active (machineChildren x.block x.msg x.depth).call
      target input s gas := by
  obtain ⟨w, n, static, link, runs⟩ := h
  intro m rel
  have entered := Sim.World.record rel (.delegate target input gas)
  obtain ⟨ran, nested⟩ := runs m entered
  have agree := ran.reflects (ih ran.1 rfl nested) (fun _ mir => (host.focus mir).mpr entered)
  let entry := s.record (.delegate target input gas)
  let q := Send.delegate target input gas
  change Reflects net used x.msg.self x.msg.self (x.answer m q)
    (e.contract.call (x.delegated e (w.oracle n static)) ⟨input.toArray⟩ entry) at agree
  have response : x.active.oracle.delegate ⟨x.active.toEnv, gas⟩ target input entry = _ :=
    link.delegate input gas
  have checked := ran.static_eq (x.delegated e (w.oracle n static)) entry static
    (fun restricted => .inr (link.inherited restricted))
  simp only [Send.delegate] at checked
  rw [response, checked]
  generalize e.contract.call (x.delegated e (w.oracle n static)) ⟨input.toArray⟩ entry = src at agree ⊢
  simp only [machineChildren, answer, q, Send.delegate] at agree ⊢
  generalize Emit.machineCall x.block x.msg x.depth ⟨.delegate, gas⟩ target 0 ⟨input.toArray⟩ m =
    actual at agree ⊢
  cases src with
  | error => cases actual <;> first | contradiction | trivial
  | ok pair =>
    obtain ⟨data, post⟩ := pair
    cases actual with
    | reverted => contradiction
    | returned =>
      obtain ⟨_, _, mir, held⟩ := agree
      exact (host.focus mir).mp held

def Send.read (target : Address) (input : List UInt8) (gas : CallGas) : Send :=
  ⟨⟨.static, gas⟩, target, 0, ⟨input.toArray⟩⟩

def reading (x : Invocation calls) (target : Address) (e : Endpoint calls)
    (inner : Oracle) : Context :=
  { x.ctx.toEnv with
    self := target, caller := x.msg.self, callvalue := 0
    immutables := e.words, oracle := inner }

def buffer : Except Failure (ByteArray × State) → Bool × List UInt8
  | .ok (data, _) => (true, data.data.toList)
  | .error f => (false, f.data.data.toList)

theorem Binding.read (link : x.Binding s target e w n static) (input : List UInt8) (gas : CallGas) :
    x.oracle.staticCall ⟨x.ctx.toEnv, gas⟩ target input s =
      buffer (e.contract.call (x.reading target e (w.oracle n true)) ⟨input.toArray⟩
        (s.enter x.msg.self target) true) := by
  rw [link.oracle]
  simp only [World.oracle, World.child, World.inspect, ctx, link.lookup, link.words, Contract.respond, Contract.call]
  cases h : e.contract.dispatch (x.reading target e (w.oracle n true)) ⟨input.toArray⟩
      (s.enter x.msg.self target) true <;> simp [reading, ctx] at h ⊢ <;> rw [h] <;> rfl

/-- Bound the response buffer, including revert data. The checked route
provides the state preservation guarantee. -/
def Read (net : Network calls) (used : Domain)
    (next : Continuation calls) (x : Invocation calls) (target : Address)
    (input : List UInt8) (gas : CallGas) (s : State) (e : Endpoint calls) : Prop :=
  let entry := s.enter x.msg.self target
  ∃ w n static, x.Binding s target e w n static ∧
    (buffer (e.contract.call (x.reading target e (w.oracle n true)) ⟨input.toArray⟩
      entry true)).2.length < 2^64 ∧
    x.Runs net used next s (.read target input gas) e (w.oracle n true) entry

theorem Read.agrees (h : x.Read net used next target input gas s e)
    (host : x.Hosted net used) (ih : x.Sound net used next) :
    Sim.Inspects (x.Rel net used) x.active (machineChildren x.block x.msg x.depth).call
      target input s gas := by
  obtain ⟨w, n, static, link, bound, runs⟩ := h
  have response : x.active.oracle.staticCall ⟨x.active.toEnv, gas⟩ target input s = _ :=
    link.read input gas
  unfold Sim.Inspects
  rw [response]
  refine ⟨bound, ?_⟩
  intro m rel
  obtain ⟨ran, nested⟩ := runs m rel
  have agree := ran.reflects (ih ran.1 rfl nested)
    (fun _ mir => ((host.focus mir).mpr rel).enter target)
  change Reflects net used x.msg.self target (x.answer m (.read target input gas))
    (e.contract.call (x.reading target e (w.oracle n true)) ⟨input.toArray⟩
      (s.enter x.msg.self target)) at agree
  have checked := ran.static_eq (x.reading target e (w.oracle n true))
    (s.enter x.msg.self target) true (fun _ => .inl rfl)
  have stable := e.contract.static_state (x.reading target e (w.oracle n true)) ⟨input.toArray⟩
    (s.enter x.msg.self target) (ran.static_entry (.inl rfl))
  simp only [Send.read] at checked
  rw [← checked] at agree
  generalize e.contract.call (x.reading target e (w.oracle n true)) ⟨input.toArray⟩
    (s.enter x.msg.self target) true = src at agree stable ⊢
  simp only [machineChildren, answer, Send.read] at agree ⊢
  generalize Emit.machineCall x.block x.msg x.depth ⟨.static, gas⟩ target 0 ⟨input.toArray⟩ m =
    actual at agree ⊢
  cases src with
  | error failure =>
    cases actual with
    | returned => contradiction
    | reverted data =>
      have eq : data = failure.data := agree
      simp [buffer, eq]
  | ok pair =>
    obtain ⟨data, post⟩ := pair
    cases actual with
    | reverted => contradiction
    | returned out after =>
      obtain ⟨eq, _, mir, held⟩ := agree
      rw [stable _ _ rfl] at held
      refine ⟨rfl, by simp [buffer, eq], (host.focus mir).mp ?_⟩
      exact ⟨held.loaded, fun a => by simpa only [State.account_enter] using held.accounts a⟩

end Omegyu.Compile.Network.Invocation
