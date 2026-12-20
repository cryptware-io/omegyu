import Omegyu.Compile.Law.Sound.Accounts

/-!
# Consuming a compiled child's execution

The code address chooses the endpoint. The message's self address chooses
the storage domain. A delegate may use a different layout representation
when the two representations describe the same states on that domain.
-/

namespace Omegyu.Compile.Network

open Evm.Gas.Replay

variable {calls : Calls} (net : Network calls) (used : Domain)

/-- Storage compatibility is a relation on represented states. Identical
layouts suffice without a separate compatibility argument. -/
def Compatible (l k : Layout) (slots : Slot.Footprint) : Prop :=
  ∀ (s : State) (m : Ir.Machine),
    (Sim.Kept l slots s m ∧ Sim.Canonical l s) ↔
      (Sim.Kept k slots s m ∧ Sim.Canonical k s)

theorem Compatible.refl (l : Layout) (slots : Slot.Footprint) : Compatible l l slots :=
  fun _ _ => Iff.rfl

structure Invocation (calls : Calls) where
  code : Endpoint calls
  block : Evm.Block
  msg : Evm.Message
  depth : Nat
  oracle : Oracle

namespace Invocation

variable (x : Invocation calls) (s : State) (m : Ir.Machine)

def ctx : Context :=
  { toBlock := x.block, self := x.msg.self, caller := x.msg.caller, origin := x.msg.origin
    tx := x.msg.tx, callvalue := x.msg.value, immutables := x.code.words, oracle := x.oracle }

theorem facts : Fits x.ctx x.block x.msg := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def active : Context := {x.ctx with input := x.msg.data}

def Hosted : Prop :=
  ∃ host, net.lookup x.msg.self = some host ∧
    Compatible host.contract.layout x.code.contract.layout (used.slots x.msg.self)

def Rel : Prop :=
  Sim.World x.code.contract.layout (used.slots x.msg.self) (net.models used x.msg.self) s m

def Covered : Prop :=
  x.code.contract.Covered (used.slots x.msg.self) x.ctx (net.models used x.msg.self)
    (machineChildren x.block x.msg x.depth) x.msg.data s

def Valid : Prop :=
  x.Hosted net used ∧ Hash.Separates keccakWords (used.slots x.msg.self) x.code.contract.layout ∧
    x.Covered net used s

variable {x net used s m} {w : Evm.World} {a : Address} {e : Endpoint calls}

theorem hosted (found : net.lookup x.msg.self = some x.code) : x.Hosted net used :=
  ⟨_, found, Compatible.refl _ _⟩

theorem Hosted.focus (host : x.Hosted net used) (mir : Emit.Mirrors x.msg.self m w) :
    net.Realizes used x.msg.self s w ↔ x.Rel net used s m := by
  obtain ⟨owner, found, compat⟩ := host
  rw [focus_iff found mir]
  constructor
  · intro h
    obtain ⟨kept, ok⟩ := (compat s m).mp ⟨h.kept, h.canonical⟩
    exact ⟨kept, ok, h.balance, h.others, h.logs, h.nonce⟩
  · intro h
    obtain ⟨kept, ok⟩ := (compat s m).mpr ⟨h.1, h.2⟩
    exact ⟨kept, ok, h.3, h.4, h.5, h.6⟩

theorem Hosted.represents (host : x.Hosted net used) :
    Represents x.code.contract (used.slots x.msg.self) (net.models used x.msg.self) s w ↔
      net.Realizes used x.msg.self s w := by
  constructor
  · rintro ⟨m, rel, mir⟩
    exact (host.focus mir).mpr rel
  · intro h
    obtain ⟨_, found, _⟩ := id host
    have mir := focus_mirrors (h.loaded.present found)
    exact ⟨_, (host.focus mir).mp h, mir⟩

theorem Rel.loaded (h : x.Rel net used s m) : net.Loaded m.world := h.4.1

theorem Valid.premises (valid : x.Valid net used s) (start : net.Realizes used x.msg.self s w) :
    CallPremises x.code.contract (used.slots x.msg.self) x.ctx (net.models used x.msg.self)
      s x.block x.msg w x.depth :=
  ⟨valid.2.1, x.facts, valid.1.represents.mpr start, valid.2.2⟩

/-- A message after the IR's payment, before running any child code. -/
structure Send where
  spec : Ir.CallSpec
  target : Address
  value : U256
  input : ByteArray

variable (net used x m) (q : Send)

/-- The very same message as the emitter uses. In particular a delegate
inherits the sender, value, storage owner and static flag. -/
def via (e : Endpoint calls) (inner : Oracle) : Invocation calls :=
  ⟨e, x.block, Emit.calleeMessage x.msg m.world q.spec.kind q.target q.value q.input,
   x.depth + 1, inner⟩

noncomputable def answer : Ir.Answer :=
  Emit.machineCall x.block x.msg x.depth q.spec q.target q.value q.input m

/-- An execution witness supplies resources, code identity and replay of
descendants. It makes no assertion about returned bytes or source effects. -/
def Executed (e : Endpoint calls) : Prop :=
  x.depth < Evm.callDepth ∧
  ∃ (g : Nat) (r : Evm.Gas.Request g) (out : Evm.Gas.Answer g 0),
    r.block = x.block ∧ r.depth = x.depth + 1 ∧
    r.msg = Emit.calleeMessage x.msg m.world q.spec.kind q.target q.value q.input ∧
    Emit.Mirrors x.msg.self m r.world ∧
    (Nonempty (e.Link q.target r out) ∧ (r.msg.static → e.contract.staticEntry r.msg.data)) ∧
    Evm.Fork.Child calls.oracle r out ∧ net.Ready (.enter r)

/-- What a parent can learn about a registered child. On success the
same world is observed from both frames. -/
def Reflects (caller owner : Address) :
    Ir.Answer → Except Failure (ByteArray × State) → Prop
  | .returned out after, .ok (data, post) =>
    out = data ∧ ∃ w, Emit.Mirrors caller after w ∧ net.Realizes used owner post w
  | .reverted out, .error failure => out = failure.data
  | _, _ => False

variable {net used x m q} {inner : Oracle}

/-- The network checks the installed selector independently of the label
in a proposed gas rule, including when the parent imposes static mode.
Reversing the parent's static flag broke the proof. -/
theorem Executed.static_entry (ran : x.Executed net m q e)
    (restricted : q.spec.kind = .static ∨ x.msg.static) :
    e.contract.staticEntry q.input := by
  obtain ⟨_, g, r, out, _, _, message, _, ⟨_, safe⟩, _⟩ := ran
  rw [message] at safe
  apply safe
  rcases restricted with kind | parent
  · simp [Emit.calleeMessage, kind]
  · simp [Emit.calleeMessage, parent]

/-- The child sees the same input in either mode. The proof rejected
substituting empty calldata for the ordinary call. -/
theorem Executed.static_eq (ran : x.Executed net m q e)
    (ctx : Context) (entry : State) (static : Bool)
    (inherits : static → q.spec.kind = .static ∨ x.msg.static) :
    e.contract.call ctx q.input entry static = e.contract.call ctx q.input entry false :=
  Contract.call_static _ _ _ _ static fun h => ran.static_entry (inherits h)

theorem Executed.reflects (ran : x.Executed net m q e)
    (valid : (x.via m q e inner).Valid net used s)
    (start : ∀ w, Emit.Mirrors x.msg.self m w →
      net.Realizes used (x.via m q e inner).msg.self s w) :
    Reflects net used x.msg.self (x.via m q e inner).msg.self (x.answer m q)
      (e.contract.call (x.via m q e inner).ctx q.input s) := by
  obtain ⟨below, g, r, out, block, depth, msg, mir, ⟨⟨hit⟩, _⟩, child, ready⟩ := ran
  let y := x.via m q e inner
  have message : r.msg = y.msg := msg
  have source := valid.premises (start _ mir)
  have premises : CallPremises e.contract (used.slots y.msg.self) { y.ctx with immutables := e.words }
      (net.models used y.msg.self) s r.block r.msg r.world r.depth := by
    rw [block, depth, message]
    exact source
  have nested : Descendants calls.oracle r := ready.children .start
  have sound := hit.sound (ctx := y.ctx) child premises nested
  obtain ⟨n, stable⟩ := hit.handles (budget := q.spec.gas.budget q.value)
    (known := fun _ => True) trivial child (fun _ => nested)
  have full : r.msg.code.size ≠ 0 := hit.loaded.symm ▸ e.code_nonempty
  have settled : Evm.settled (q.spec.gas.budget q.value) x.block r.msg x.depth n r.world =
      .ok (out.result.visible, out.result.world r.world) := by
    have atFuel := stable n (Nat.le_refl _)
    rw [ite_eq_right full, block, depth] at atFuel
    simp only [Evm.settled, Evm.answer, Nat.not_le.mpr below, ↓reduceIte, full]
    exact atFuel
  have agrees : Emit.Answers x.msg.self (x.answer m q) out.result.visible
      (out.result.world r.world) :=
    Emit.machineCall_answer (spec := q.spec) mir msg.symm below full settled
  have input : r.msg.data = q.input := congrArg Evm.Message.data msg
  rw [input] at sound
  change Matches e.contract (used.slots y.msg.self) (net.models used y.msg.self) r.world
    (e.contract.call y.ctx q.input s) (result r.world out.result) at sound
  change Reflects net used x.msg.self y.msg.self (x.answer m q) (e.contract.call y.ctx q.input s)
  unfold result at sound
  generalize out.result.visible = o at agrees sound
  generalize x.answer m q = reply at agrees ⊢
  generalize e.contract.call y.ctx q.input s = response at sound ⊢
  cases response with
  | error failure =>
    cases o <;> cases reply <;> try contradiction
    exact (show _ = _ from agrees).symm.trans sound.1
  | ok pair =>
    obtain ⟨data, post⟩ := pair
    cases o <;> cases reply <;> try contradiction
    exact ⟨agrees.1.symm.trans sound.1, _, agrees.2, valid.1.represents.mp sound.2⟩

end Invocation
end Omegyu.Compile.Network
