import Omegyu.Compile.Resources.Endpoint

/-!
# Reusing compiled callees through a graph of calls

The graph is indexed by code address. Check each reached request
against its loaded image, mode and actual grant. A registered address
cannot fall through to the foreign-call premise on a failed check.
Reachability includes callbacks. Replay induction uses the remaining
EVM call depth, so registration imposes no acyclicity condition.
-/

namespace Omegyu.Evm.Gas.Replay

structure Site where
  original : World
  depth : Nat
  initial : Nat
  journal : Journal
  root : Frame

def Site.enter {g : Nat} (r : Request g) : Site :=
  ⟨r.original, r.depth, g, r.journal, .enter r.block r.msg r.world⟩

/-- A child that actually ran, including the parent's updated journal
and the exact gas passed after the 63/64 rule. -/
inductive Edge (oracle : Oracle) (s : Site) : {g : Nat} → Request g → Answer g 0 → Option Nat → Prop where
  | called {g j f sub o u j' left budget a warm}
      (here : Visit @oracle s.original s.depth s.initial s.journal s.root g j f budget)
      (hit : Call oracle s.original s.depth g j f sub o u j' left)
      (below : s.depth < callDepth) (site : Boundary f sub a)
      (access : Accesses Fork.prague.spec s.original j f warm)
      (out : Answer (grant s.original j g f) 0)
      (child : Fork.Child oracle (request s.original s.depth g j f sub warm) out) :
      Edge @oracle s (request s.original s.depth g j f sub warm) out budget

theorem Edge.executed {budget : Option Nat} {oracle : Oracle} {s : Site} {g : Nat} {r : Request g} {out : Answer g 0}
    (edge : Edge oracle s r out budget) : Fork.Child oracle r out := by
  cases edge
  assumption

inductive Reached (oracle : Oracle) (root : Site) : Site → Prop where
  | start : Reached @oracle root root
  | child {budget : Option Nat} {s : Site} {g : Nat} {r : Request g} {out : Answer g 0}
      (prior : Reached @oracle root s) (hit : Edge oracle s r out budget) :
      Reached @oracle root (.enter r)

end Omegyu.Evm.Gas.Replay

namespace Omegyu.Compile

open Evm.Gas Evm.Gas.Replay

structure Network (calls : Calls) where
  deployments : Std.HashMap Address (Endpoint calls) := {}

/-- A typed caller requires the declared result and mutability as well
as unambiguous dispatch. A selector alone would not suffice. -/
def Endpoint.Supports (e : Endpoint calls) (sig : Sig) : Prop :=
  sig.AnsweredBy e.contract.methods ∧
    ∀ m ∈ e.contract.methods, m.selector = selector sig.name sig.params → sig.reaches m

instance (e : Endpoint calls) (sig : Sig) : Decidable (e.Supports sig) := by
  unfold Endpoint.Supports
  infer_instance

theorem Endpoint.Supports.wired {e : Endpoint calls} {sig : Sig} (supported : e.Supports sig) :
    (∀ m ∈ e.contract.methods, m.selector = selector sig.name sig.params → sig.reaches m) ∧
      ∀ m ∈ e.contract.methods.find? sig.reaches, sig.view → m.mutability = .view := by
  refine ⟨supported.2, ?_⟩
  intro m member view
  have wired := supported.1
  unfold Sig.AnsweredBy at wired
  rw [show e.contract.methods.find? sig.reaches = some m from member] at wired
  have same : m.sig = sig := Option.some.inj wired
  rw [← same] at view
  exact of_decide_eq_true view

namespace Network

variable {calls : Calls} (net : Network calls)
  {g : Nat} {r : Evm.Gas.Request g} {out : Answer g 0} {root s : Site}

def empty : Network calls := {}

def lookup (address : Address) : Option (Endpoint calls) := net.deployments[address]?

def install (address : Address) (endpoint : Endpoint calls) : Network calls :=
  ⟨net.deployments.insert address endpoint⟩

theorem lookup_install (address : Address) (endpoint : Endpoint calls) (a : Address) :
    (net.install address endpoint).lookup a =
      if address = a then some endpoint else net.lookup a := by
  simp [install, lookup, Std.HashMap.getElem?_insert]

/-- A computed link retains the address and the evidence identifying
the registered endpoint. A failed lookup or a failed check returns none. -/
structure Resolution (r : Evm.Gas.Request g) (out : Answer g 0) where
  address : Address
  endpoint : Endpoint calls
  registered : net.lookup address = some endpoint
  link : endpoint.Link address r out
  staticEntry : r.msg.static → endpoint.contract.staticEntry r.msg.data

def resolve (r : Evm.Gas.Request g) (out : Answer g 0) : Option (net.Resolution r out) :=
  match r.msg.codeAddress with
  | none => none
  | some addr =>
    match found : net.lookup addr with
    | none => none
    | some e =>
      match e.link addr r out with
      | none => none
      | some hit =>
        if safe : r.msg.static → e.contract.staticEntry r.msg.data then
          some ⟨addr, e, found, hit, safe⟩
        else none

/-- Only an unregistered address can require foreign replay evidence. -/
def Permitted (budget : Option Nat) (addr : Address) (r : Evm.Gas.Request g) (out : Answer g 0) : Prop :=
  match net.lookup addr with
  | some _ => (net.resolve r out).isSome
  | none => Handles calls.oracle (fun _ => False) r out budget

def Ready (root : Site) : Prop :=
  ∀ ⦃budget : Option Nat⦄ ⦃s : Site⦄ ⦃g : Nat⦄ ⦃r : Evm.Gas.Request g⦄ ⦃out : Answer g 0⦄,
    Replay.Reached calls.oracle root s → Edge calls.oracle s r out budget →
    ∀ a, r.msg.codeAddress = some a → net.Permitted budget a r out

variable {net} {budget : Option Nat}

/-- One rule for the root, its descendants and calls back to the root. -/
theorem Ready.children (ready : net.Ready root) (atSite : Replay.Reached calls.oracle root s) :
    Children calls.oracle s.original s.depth s.initial s.journal s.root := by
  let known : Registry := fun r => Replay.Reached calls.oracle root (.enter r)
  have links : ∀ site, Replay.Reached calls.oracle root site →
      Links calls.oracle known site.original site.depth site.initial site.journal site.root := by
    intro site here k j f sub o u j' left cap visit hit below addr warm boundary access reply ran
    have edge := Edge.called (s := site) visit hit below boundary access reply ran
    have ok := ready here edge addr boundary.target
    unfold Permitted at ok
    split at ok
    · obtain ⟨matched, _⟩ := Option.isSome_iff_exists.mp ok
      exact matched.link.handles (known := known) (.child here edge)
    · exact fun active _ => ok active (fun h => False.elim h)
  intro k j f sub o u j' left cap visit hit
  exact Links.children (known := known) (links s atSite)
    (fun {_ r} nested => links (.enter r) nested) visit hit

/-- Restrict replay evidence to any reached subtree. -/
theorem Ready.within (ready : net.Ready root) (here : Replay.Reached calls.oracle root s) :
    net.Ready s := by
  intro cap t k req answer path edge
  have reached : Replay.Reached calls.oracle root t := by
    clear edge
    induction path with
    | start => exact here
    | child _ hit ih => exact .child ih hit
  exact ready reached edge

theorem Ready.resolved (ready : net.Ready root)
    (prior : Replay.Reached calls.oracle root s) (edge : Edge calls.oracle s r out budget)
    {addr : Address} {e : Endpoint calls}
    (target : r.msg.codeAddress = some addr) (known : net.lookup addr = some e) :
    Nonempty (e.Link addr r out) ∧ (r.msg.static → e.contract.staticEntry r.msg.data) := by
  have accepted := ready prior edge addr target
  rw [Permitted, known] at accepted
  obtain ⟨hit, _⟩ := Option.isSome_iff_exists.mp accepted
  have addrEq := Option.some.inj (hit.link.target.symm.trans target)
  have eq : hit.endpoint = e := Option.some.inj (hit.registered.symm.trans (addrEq.symm ▸ known))
  subst e
  exact ⟨⟨addrEq ▸ hit.link⟩, hit.staticEntry⟩

theorem Ready.link (ready : net.Ready root)
    (prior : Replay.Reached calls.oracle root s) (edge : Edge calls.oracle s r out budget)
    {addr : Address} {e : Endpoint calls}
    (target : r.msg.codeAddress = some addr) (known : net.lookup addr = some e) :
    Nonempty (e.Link addr r out) :=
  (ready.resolved prior edge target known).1

/-- Reuse the callee's own compilation theorem. The remaining source
premises belong to the child's state and its DSL environment. -/
theorem Ready.call (ready : net.Ready root)
    (prior : Replay.Reached calls.oracle root s) (edge : Edge calls.oracle s r out budget)
    {addr : Address} {e : Endpoint calls}
    (target : r.msg.codeAddress = some addr) (known : net.lookup addr = some e)
    {used : Slot.Footprint} {ctx : Context} {models : Sim.Models ctx.self} {st : State}
    (source : CallPremises e.contract used { ctx with immutables := e.words } models
      st r.block r.msg r.world r.depth) :
    Matches e.contract used models r.world
      (e.contract.call { ctx with immutables := e.words } r.msg.data st)
      (Replay.result r.world out.result) := by
  obtain ⟨hit⟩ := ready.link prior edge target known
  exact hit.sound edge.executed source (ready.children (.child prior edge))

/-- For a typed method the response is the callee's source response,
encoded at the wire boundary. The dispatch and mode checks are decidable. -/
theorem Ready.respond (ready : net.Ready root)
    (prior : Replay.Reached calls.oracle root s) (edge : Edge calls.oracle s r out budget)
    {addr : Address} {e : Endpoint calls}
    (target : r.msg.codeAddress = some addr) (known : net.lookup addr = some e)
    {sig : Sig} {args : List U256} (supported : e.Supports sig)
    (payload : r.msg.data = (Omegyu.Request.method sig args).data)
    {used : Slot.Footprint} {ctx : Context} {models : Sim.Models ctx.self} {st : State}
    (source : CallPremises e.contract used { ctx with immutables := e.words } models
      st r.block r.msg r.world r.depth) :
    Matches e.contract used models r.world
      ((e.contract.respond false .plain (.method sig args) { ctx with immutables := e.words } st).map
        fun (ws, post) => (wordBytes ws, post)) (Replay.result r.world out.result) := by
  have answer := ready.call prior edge target known source
  rw [payload, Contract.call_respond] at answer
  · exact answer
  · rintro _ _ eq
    cases eq
    exact supported.wired

end Network
end Omegyu.Compile
