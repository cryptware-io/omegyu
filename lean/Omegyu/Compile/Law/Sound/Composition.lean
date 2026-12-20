import Omegyu.Compile.Law.Sound.Modes
import Omegyu.Compile.Law.Sound.Native
import Omegyu.Compile.Law.Sound.Scope

/-!
# Contract boundaries in a registered network

Give an invariant on the source invocations the application admits.
For each reached site, give the input obligations of another invocation
or a specification for code outside the registry. Induction is on the
remaining depth, never on the graph of addresses. The same invariant
can therefore cover callbacks, self calls and delegation.

Source coverage is uniform over the IR machines representing a reached
state. It needs a funded child witness for each such machine. Replay
of the transaction independently checks the actual grants and journals.
-/

namespace Omegyu.Compile.Network

open Evm.Gas Evm.Gas.Replay

variable {calls : Calls} {net : Network calls} {used : Domain}
  {x : Invocation calls} {s : State} {m : Ir.Machine} {e : Endpoint calls}
  {a : Address} {g : Nat} {r : Evm.Gas.Request g} {out : Answer g 0}
  {root site : Site} {budget : Option Nat}

/-- A reached execution supplies the witness when the actual site
corresponds to the represented machine after payment. -/
theorem Ready.executed (ready : net.Ready root)
    (prior : Replay.Reached calls.oracle root site) (edge : Edge calls.oracle site r out budget)
    {q : Invocation.Send} (known : net.lookup q.target = some e)
    (block : r.block = x.block) (depth : site.depth = x.depth)
    (msg : r.msg = Emit.calleeMessage x.msg m.world q.spec.kind q.target q.value q.input)
    (paid : Emit.Mirrors x.msg.self m r.world) : x.Executed net m q e := by
  have below : site.depth < Evm.callDepth ∧ r.depth = site.depth + 1 := by
    cases edge
    exact ⟨by assumption, rfl⟩
  exact ⟨depth ▸ below.1, g, r, out, block, depth ▸ below.2, msg, paid,
    ready.resolved prior edge (by rw [msg]; rfl) known, edge.executed,
    ready.within (.child prior edge)⟩

namespace Invocation

variable {next : Continuation calls}

theorem Rel.external (rel : x.Rel net used s m) (host : x.Hosted net used)
    (unknown : net.lookup a = none) :
    used.external.rel a (s.account x.msg.self a) (snapshot m.world a) := by
  have ne : a ≠ x.msg.self := by
    rintro rfl
    obtain ⟨_, h, _⟩ := host
    rw [h] at unknown
    contradiction
  rw [State.account, ite_eq_right ne]
  exact (rel.4.2 a ne).external unknown

/-- Unregistered native addresses can be covered at any depth, using
only the external code invariant and the source read provider. -/
theorem native {run : Evm.Native} (host : x.Hosted net used)
    (unknown : net.lookup a = none) (below : x.depth < Evm.callDepth)
    (registered : x.msg.tx.precompiles a = some run)
    (empty : ∀ src image, used.external.rel a src image → image.code.size = 0)
    {input : List UInt8} {gas : CallGas}
    (provider : x.oracle.staticCall ⟨x.ctx.toEnv, gas⟩ a input s =
      Evm.Native.inspect run input gas.budget) :
    Sim.Interacts (x.Rel net used) x.active (machineChildren x.block x.msg x.depth)
      (.staticCall a input gas) s :=
  Sim.Inspects.native input registered
    (fun _ rel => empty _ _ (Rel.external rel host unknown)) provider x.depth below

/-- A known target has only its own input obligations. A foreign
specification cannot justify a registered call, even on bad input.
Constructor execution has its own agreement condition. -/
def Boundary (net : Network calls) (used : Domain) (next : Continuation calls)
    (x : Invocation calls) (record : CallRecord) (s : State) : Prop :=
  let external := Sim.Interacts (x.Rel net used) x.active
    (machineChildren x.block x.msg x.depth) record s
  match record with
  | .call i gas =>
    match net.lookup i.target with
    | some e => ∀ made, s.calling (Sim.mode i.request).noTransfer x.msg.self i gas = .ok made →
        x.Direct net used next i gas made e
    | none => external
  | .delegate target input gas =>
    match net.lookup target with
    | some e => x.Delegate net used next target input gas s e
    | none => external
  | .staticCall target input gas =>
    match net.lookup target with
    | some e => x.Read net used next target input gas s e
    | none => external
  | .hasCode target =>
    match net.lookup target with
    | some _ => x.oracle.hasCode target (s.account x.msg.self target) = true
    | none => external
  | .create _ => external

theorem Boundary.interacts {record : CallRecord} (h : x.Boundary net used next record s)
    (host : x.Hosted net used) (ih : x.Sound net used next) :
    Sim.Interacts (x.Rel net used) x.active (machineChildren x.block x.msg x.depth) record s := by
  cases record with
  | call i gas =>
    cases found : net.lookup i.target <;> simp only [Boundary, found] at h
    · exact h
    · exact fun made paid => (h made paid).answers host found ih
  | delegate a data gas =>
    cases found : net.lookup a <;> simp only [Boundary, found] at h
    · exact h
    · exact h.agrees host ih
  | staticCall a data gas =>
    cases found : net.lookup a <;> simp only [Boundary, found] at h
    · exact h
    · exact h.agrees host ih
  | hasCode a =>
    cases found : net.lookup a <;> simp only [Boundary, found] at h
    · exact h
    · intro m rel
      obtain ⟨live, bound⟩ := rel.code found
      exact ⟨bound, h.trans (decide_eq_true live).symm⟩
  | create => exact h

def requirements (x : Invocation calls) (s : State) : Sim.Requirements :=
  Sim.Requirements.call x.code.contract x.ctx x.msg.data s

/-- Give one footprint per storage owner. Re-entry checks its accesses
against the very same footprint, including writes on reverting paths. -/
structure Admitted (net : Network calls) (used : Domain) (next : Continuation calls)
    (x : Invocation calls) (s : State) : Prop where
  hosted : x.Hosted net used
  separates : Hash.Separates keccakWords (used.slots x.msg.self) x.code.contract.layout
  reached : (x.requirements s).Holds (used.slots x.msg.self) (x.Boundary net used next)

theorem Admitted.valid (input : x.Admitted net used next s) (ih : x.Sound net used next) :
    x.Valid net used s := by
  refine ⟨input.hosted, input.separates, (Sim.Requirements.call_iff ..).mpr
    ⟨input.reached.1, ?_⟩⟩
  intro p mem
  exact (input.reached.2 p mem).interacts input.hosted ih

end Invocation

/-- The application supplies an invariant, without a recursion measure
or any ordering on the installed endpoints. -/
def Closed (net : Network calls) (used : Domain) (domain : Invocation.Continuation calls) : Prop :=
  ∀ ⦃x s⦄, domain x s → x.Admitted net used domain s

variable {domain : Invocation.Continuation calls}

theorem Closed.valid (closed : net.Closed used domain) (input : domain x s) :
    x.Valid net used s := by
  suffices aux : ∀ n : Nat, ∀ ⦃y t⦄, Evm.callDepth - y.depth < n → domain y t →
      y.Valid net used t from aux _ (Nat.lt_succ_self _) input
  intro n
  induction n with
  | zero => intro y t lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    intro y t lt current
    apply (closed current).valid
    intro z u below depth child
    exact ih (by omega) child

theorem Closed.premises (closed : net.Closed used domain) (input : domain x s)
    {w : Evm.World} (start : net.Realizes used x.msg.self s w) :
    CallPremises x.code.contract (used.slots x.msg.self) x.ctx (net.models used x.msg.self)
      s x.block x.msg w x.depth :=
  (closed.valid input).premises start

open Resources

variable {t : Envelope} {receipt : Receipt t} {b : Evm.Block} {w : Evm.World}
  {oracle : Oracle} {rule : Rule}

def transaction (e : Endpoint calls) (t : Envelope) (b : Evm.Block) (addr : Address)
    (oracle : Oracle) : Invocation calls :=
  ⟨e, b, t.message addr e.code, 0, oracle⟩

def entry (e : Endpoint calls) (b : Evm.Block) (w : Evm.World) (addr : Address)
    (receipt : Receipt t) : Site :=
  ⟨w, 0, t.budget .prague, t.warm b w addr, .enter b (t.message addr e.code) receipt.entered⟩

/-- A transaction sent to a registered endpoint. The closure proves the
source interaction obligations. Network readiness discharges replay at
the actual child grants. Both uniform and input-dependent quotes apply. -/
theorem Closed.call_sound (closed : net.Closed used domain)
    (known : net.lookup a = some e) (loaded : net.Loaded w)
    (sent : t.to = some a) (ordinary : a ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact calls.oracle t b w = .ok receipt)
    (quote : e.quote t.data = some rule)
    (enough : rule.budget.gas.eval receipt.otherGas ≤ t.budget .prague)
    (start : net.Realizes used a s receipt.entered)
    (input : domain (transaction e t b a oracle) s)
    (ready : net.Ready (entry e b w a receipt)) :
    Settled e.contract (used.slots a) (net.models used a) receipt
        (e.contract.call (invocation t b a oracle e.words) t.data s) ∧
      rule.budget.Holds 0 receipt.events ∧
      receipt.gasUsed ≤ receipt.ceiling rule.budget := by
  have code := (loaded a e known).1
  have installed : Installed e.contract e.image.program a e.words w :=
    ⟨⟨e.share, e.image.compiled⟩, ⟨e.immutables, rfl⟩,
      ⟨code, .inr (by rw [code]; exact e.code_nonempty)⟩⟩
  obtain ⟨selected, capacity, estimate, found, fits⟩ :=
    e.valid quote (by have := Evm.Fork.data_size billed; omega)
  have held := (installed.ensures sent ordinary billed selected
    ((inspector e.contract e.image.program calls.replies).covers found)).holds fits
  have bound := (receipt.budget held).1
  refine ⟨?_, held, bound⟩
  exact installed.metered (rule := rule) (ctx := invocation t b a oracle)
    sent ordinary billed selected found fits enough capacity (closed.premises input start)
    (fun _ => ready.children .start)

open Lifetime

variable {c : Contract} {plan : c.ResourcePlan} {fuel : Nat} {share : Bool}
  {build : Checked plan calls.replies fuel share} {v : c.ctorResult.denote}
  {storage : Loc → U256} {xs : List (Lifetime.Call a)}

/-- A direct transaction in the lifetime of a registered installation.
Outside accounts are supplied at entry. The receiver's storage instead
comes from the preceding transaction, starting at the constructor. -/
structure Linked (net : Network calls) (used : Domain) (domain : Invocation.Continuation calls)
    (build : Checked plan calls.replies fuel share) (v : c.ctorResult.denote)
    (w : Evm.World) (storage : Loc → U256) (tx : Lifetime.Call a) : Prop where
  sent : tx.tx.to = some a
  billed : transact calls.oracle tx.tx tx.block w = .ok tx.receipt
  enough : (plan.ruleFor tx.tx.data).val.budget.gas.eval tx.receipt.otherGas ≤ tx.tx.budget .prague
  outside : tx.outside.models = net.models used a
  input : domain (transaction (build.endpoint (calls := calls) v) tx.tx tx.block a tx.external)
    (tx.outside.state storage (c.ctorResult.encode v))
  ready : net.Ready (entry (build.endpoint (calls := calls) v) tx.block w a tx.receipt)

theorem Closed.admissible (closed : net.Closed used domain)
    (linked : Throughout c (c.ctorResult.encode v) (net.Linked used domain build v) w storage xs) :
    Throughout c (c.ctorResult.encode v)
      (Call.Admissible build (used.slots a) (c.ctorResult.encode v)) w storage xs := by
  induction xs generalizing w storage with
  | nil => trivial
  | cons tx xs ih =>
    obtain ⟨h, rest⟩ := linked
    refine ⟨⟨⟨h.sent, h.billed, h.enough, fun _ => h.ready.children .start⟩, ?_⟩,
      fun kept => ih (rest kept)⟩
    have covered := (closed.valid h.input).2.2
    unfold Invocation.Covered at covered
    have data : (transaction (build.endpoint (calls := calls) v) tx.tx tx.block a tx.external).msg.data =
        tx.tx.data := by simp [transaction, Envelope.message, h.sent]
    rw [data] at covered
    rw [h.outside]
    exact covered

/-- Apply the result of `Checked.deploy_calls_sound` to a network history.
The installed endpoint is bound to the constructor result once. -/
theorem Closed.history (closed : net.Closed used domain) {post : Except Failure State}
    (history : Follows build (used.slots a) a receipt post)
    (linked : ∀ state, post = .ok state → Retained receipt a →
      ∀ v, state.immutables = c.ctorResult.encode v →
        Throughout c state.immutables (net.Linked used domain build v)
          receipt.settled state.storage xs) :
    Lifetime.Agrees build (used.slots a) receipt xs post := by
  cases post with
  | error => exact history
  | ok state =>
    refine ⟨history.1, fun kept => history.2 kept xs ?_⟩
    obtain ⟨value, words⟩ := (history.1.1 kept).installed.typed
    have path := linked state rfl kept value words
    rw [words] at path ⊢
    exact closed.admissible path

end Omegyu.Compile.Network
