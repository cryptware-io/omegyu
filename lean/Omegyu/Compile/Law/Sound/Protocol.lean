import Omegyu.Compile.Law.Sound.Linked
import Omegyu.Compile.Law.Sound.Transitions
import Omegyu.Compile.Resources.Provider
import Omegyu.Logic.Invariant

/-!
# Invariants across a registered network

Each transaction selects one installed endpoint. The source state comes
from the preceding checkpoint for every participant. The network proof
relates the changed accounts, including child effects, to the same settled
world. A revert restores all stores. Every registered image must survive.

With passing controls, using a stale world or discarding immutable
words broke `move` and `installed`. Copying one store to all accounts
broke `commit` and `state_stores`. Admitting deletion broke `settle`.
Moving freshness or the checkpoint to a different world broke `realizes`
and `enter`. Clearing all stores on revert broke `Event.sound`. Ignoring
successful writes broke `Preserves.invariant`. Dropping gas charges
broke `Preserves.history`.
-/

namespace Omegyu.Compile.Network

open Evm.Gas

variable {calls : Calls} {net : Network calls} {used : Domain}
  {domain : Invocation.Continuation calls} {foreign : World}
  {addr : Address} {e : Endpoint calls} {w u : Evm.World} {stores : Stores}
  {t : Envelope} {r : Receipt t}

/-- A settled network with its source-level persistent fields. -/
structure Position where
  world : Evm.World
  stores : Stores

/-- Each endpoint has the expected runtime and the covered storage
agrees with the same source world. -/
structure RepresentsAll (net : Network calls) (used : Domain) (stores : Stores)
    (w : Evm.World) : Prop where
  loaded : net.Loaded w
  slots : ∀ a ep, net.lookup a = some ep →
    Persistent ep.contract (used.slots a) a (stores a) w

namespace RepresentsAll

theorem move (h : net.RepresentsAll used stores w)
    (same : ∀ a ep, net.lookup a = some ep → Resident.Preserved a w u) :
    net.RepresentsAll used stores u where
  loaded a ep hit :=
    ⟨(same a ep hit).code.trans (h.loaded a ep hit).1, (h.loaded a ep hit).2⟩
  slots a ep hit := (h.slots a ep hit).move (same a ep hit).slots

theorem installed (h : net.RepresentsAll used stores w) (hit : net.lookup addr = some e) :
    Installed e.contract e.image.program addr e.words w :=
  ⟨⟨_, e.image.compiled⟩, ⟨e.immutables, rfl⟩,
    ⟨(h.loaded _ _ hit).1, .inr (by rw [(h.loaded _ _ hit).1]; exact e.code_nonempty)⟩⟩

/-- Committing the outer frame also commits the final persistent state
of every nested frame, including callers that were entered again. -/
theorem commit {s : State} (hit : net.lookup addr = some e)
    (rep : Represents e.contract (used.slots addr) (net.models used addr) s w) :
    net.RepresentsAll used (s.stores addr) w := by
  have world := (represents_iff hit).mp rep
  exact ⟨world.loaded, fun a _ found =>
    ((represents_iff found).mpr (world.enter a)).persistent⟩

theorem settle (h : net.RepresentsAll used stores w) (done : r.settled = r.finalize w)
    (live : ∀ a ep, net.lookup a = some ep → Retained r a) :
    net.RepresentsAll used stores r.settled :=
  h.move fun a ep found => by
    rw [done]
    have same := Resident.Preserved.finalize r w a
    rw [ite_eq_right (live a ep found)] at same
    exact same

end RepresentsAll

/-- Rehydrate a transaction from persistent fields, the actual nonce and
balance after payment, and the immutables of each registered image. -/
def account (net : Network calls) (stores : Stores) (w : Evm.World) (a : Address) : Account :=
  { storage := stores a, nonce := (w.account a).nonce, balance := (w.account a).balance
    immutables := ((net.lookup a).map Endpoint.words).getD [] }

def state (net : Network calls) (stores : Stores) (w : Evm.World) (a : Address) : State :=
  { toAccount := net.account stores w a, others := net.account stores w }

theorem state_stores (net : Network calls) (stores : Stores) (w : Evm.World) (a : Address) :
    (net.state stores w a).stores a = stores := by
  funext x
  simp only [State.stores, State.account]
  split
  · subst x; rfl
  · rfl

theorem RepresentsAll.realizes (current : net.RepresentsAll used stores w)
    (fresh : Fresh w addr)
    (outside : ∀ a, net.lookup a = none →
      used.external.rel a (net.account stores w a) (snapshot w a)) :
    net.Realizes used addr (net.state stores w addr) w := by
  refine ⟨current.loaded, ?_⟩
  intro a
  have same : (net.state stores w addr).account addr a = net.account stores w a := by
    unfold State.account
    split
    · subst a; rfl
    · rfl
  rw [same]
  refine ⟨rfl, outside a, ?_⟩
  intro ep found
  have held := current.slots a ep found
  refine ⟨rfl, by simp [focus, fresh.logs, account], ?_, ?_⟩
  · intro p mem path τ direct
    have valid := held.canonical p mem path τ direct
    cases reg : p.decl.region <;> rw [reg] at valid <;> exact valid
  · intro p mem path τ direct key index cell tracked
    have sameCell : Sim.region (focus w a) p.decl.region =
        Sim.region { storage := w.sload a } p.decl.region := by
      cases p.decl.region
      · rfl
      · funext
        simp only [Sim.region, focus, Evm.World.tload, fresh.transient]
        rfl
    rw [sameCell]
    apply held.kept p mem path τ direct key index _ tracked
    cases reg : p.decl.region <;> rw [reg] at cell <;> exact cell

/-- No storage or representation premise about a registered endpoint
is required at the next entry. -/
theorem RepresentsAll.enter {b : Evm.Block}
    (h : net.RepresentsAll used stores w) (hit : net.lookup addr = some e)
    (sent : t.to = some addr) (billed : transact calls.oracle t b w = .ok r)
    (outside : ∀ a, net.lookup a = none →
      used.external.rel a (net.account stores r.entered a) (snapshot r.entered a)) :
    net.RepresentsAll used stores r.rollback ∧
      net.Realizes used addr (net.state stores r.entered addr) r.entered := by
  obtain ⟨checkpoint, payment⟩ := Resident.payment sent billed
  have back : net.RepresentsAll used stores r.rollback :=
    h.move fun _ _ found => by
      rw [checkpoint]
      exact (Resident.Preserved.reserved t b (h.installed found)).1
  have current : net.RepresentsAll used stores r.entered :=
    back.move fun _ _ _ => Resident.Preserved.transfer payment
  have resident : Resident e.contract e.image.program (used.slots addr) addr e.words
      (stores addr) w := ⟨h.installed hit, h.slots _ _ hit⟩
  have fresh := (resident.enter sent billed).2.2
  exact ⟨back, current.realizes fresh outside⟩

/-- One billed transaction to any registered endpoint. Its budget can
come from the ordinary quote or a linked method certificate. -/
structure Event (net : Network calls) where
  address : Address
  endpoint : Endpoint calls
  registered : net.lookup address = some endpoint
  block : Evm.Block
  tx : Envelope
  receipt : Receipt tx
  budget : Budget
  depth : Nat := 1024

namespace Event

variable (x : Event net)

def ctx (foreign : World) : Context :=
  invocation x.tx x.block x.address ((net.source foreign).oracle x.depth) x.endpoint.words

def before (s : Position) : State :=
  net.state s.stores x.receipt.entered x.address

def execute (foreign : World) (s : Position) : Except Failure (ByteArray × State) :=
  x.endpoint.contract.call (x.ctx foreign) x.tx.data (x.before s)

def advance (foreign : World) (s : Position) : Position :=
  ⟨x.receipt.settled, match x.execute foreign s with
    | .ok (_, post) => post.stores x.address
    | .error _ => s.stores⟩

def ceiling : Nat := x.receipt.ceiling x.budget

/-- A linked method can use a tighter bound than the unconditional
estimate. The actual child requests must meet its dependency conditions. -/
inductive Funding (w : Evm.World) : Prop where
  | quote {rule : Resources.Rule}
      (selected : x.endpoint.quote x.tx.data = some rule)
      (budget : x.budget = rule.budget)
      (enough : rule.budget.gas.eval x.receipt.otherGas ≤ x.tx.budget .prague)
  | linked {sig : Sig} {via : Option (Dependency calls)} {rule : Resources.Rule}
      (m : MethodCost x.endpoint sig via)
      (selected : (Resources.Route.method sig).Selects x.tx.data)
      (quoted : x.endpoint.quote x.tx.data = some rule)
      (budget : x.budget = m.price.budget)
      (backing : Dependency.Assumes via (entry x.endpoint x.block w x.address x.receipt))
      (enough : m.price.bound.total.gas ≤ x.tx.budget .prague)

structure Admitted (used : Domain) (domain : Invocation.Continuation calls)
    (foreign : World) (allow : Context → Prop) (s : Position) : Prop where
  sent : x.tx.to = some x.address
  ordinary : x.address ∉ Evm.Fork.prague.system.precompiles
  billed : transact calls.oracle x.tx x.block s.world = .ok x.receipt
  funding : x.Funding s.world
  ready : net.Ready (entry x.endpoint x.block s.world x.address x.receipt)
  outside : ∀ a, net.lookup a = none →
    used.external.rel a (net.account s.stores x.receipt.entered a) (snapshot x.receipt.entered a)
  input : domain (transaction x.endpoint x.tx x.block x.address ((net.source foreign).oracle x.depth))
    (x.before s)
  allowed : allow { x.ctx foreign with input := x.tx.data }
  retained : ∀ a ep, net.lookup a = some ep → Retained x.receipt a

variable {x} {allow : Context → Prop} {s : Position}

/-- Both pricing modes give source agreement and a checked resource
ceiling for the same receipt. The next stores come from the dispatcher. -/
theorem sound (closed : net.Closed used domain)
    (prior : net.RepresentsAll used s.stores s.world)
    (ok : x.Admitted used domain foreign allow s) :
    Settled x.endpoint.contract (used.slots x.address) (net.models used x.address)
      x.receipt (x.execute foreign s) ∧ x.budget.Holds 0 x.receipt.events ∧
      net.RepresentsAll used (x.advance foreign s).stores (x.advance foreign s).world := by
  obtain ⟨back, start⟩ := prior.enter x.registered ok.sent ok.billed ok.outside
  have checked : Settled x.endpoint.contract (used.slots x.address) (net.models used x.address)
      x.receipt (x.execute foreign s) ∧ x.budget.Holds 0 x.receipt.events := by
    cases ok.funding with
    | quote selected budget enough =>
      have result := closed.call_sound x.registered prior.loaded ok.sent ok.ordinary ok.billed
        selected enough start ok.input ok.ready
      exact ⟨result.1, budget.symm ▸ result.2.1⟩
    | linked m selected quoted budget backing enough =>
      have result := closed.linked m x.registered prior.loaded ok.sent ok.ordinary ok.billed
        selected backing enough quoted start ok.input (ok.ready.children .start)
      exact ⟨result.1, budget.symm ▸ result.2.1⟩
  refine ⟨checked.1, checked.2, ?_⟩
  have outcome := checked.1
  unfold advance
  cases run : x.execute foreign s with
  | error f =>
    rw [run] at outcome
    exact back.settle outcome.2 ok.retained
  | ok pair =>
    obtain ⟨data, post⟩ := pair
    rw [run] at outcome
    obtain ⟨_, _, _, rep, final⟩ := outcome
    exact (RepresentsAll.commit x.registered rep).settle final ok.retained

end Event

/-- Every registered dispatcher must preserve the property for the
admitted requests. The source oracle and constructor words are fixed by
the registry, independently of the application proof. -/
def Preserves (net : Network calls) (foreign : World) (allow : Context → Prop)
    (P : Stores → Prop) : Prop :=
  ∀ a ep, net.lookup a = some ep → ep.contract.All (Stores.Preserves P fun c =>
    c.self = a ∧ c.immutables = ep.words ∧ (∃ d, c.oracle = (net.source foreign).oracle d) ∧ allow c)

def system (net : Network calls) (used : Domain) (domain : Invocation.Continuation calls)
    (foreign : World) (allow : Context → Prop) (first : Position) :
    TransitionSystem Position (Event net) where
  initial s := s = first
  step s x t := x.Admitted used domain foreign allow s ∧ t = x.advance foreign s

variable {allow : Context → Prop} {P : Stores → Prop} {first : Position}

/-- Lift the per-handler laws to execution of the installed bytecode.
The conclusion includes the representation needed by the next call. -/
theorem Preserves.invariant (law : net.Preserves foreign allow P)
    (closed : net.Closed used domain)
    (installed : net.RepresentsAll used first.stores first.world) (initial : P first.stores) :
    (net.system used domain foreign allow first).Invariant
      (fun s => net.RepresentsAll used s.stores s.world ∧ P s.stores) where
  initial _ start := by cases start; exact ⟨installed, initial⟩
  preserve s x t step prior := by
    obtain ⟨ok, rfl⟩ := step
    refine ⟨(Event.sound closed prior.1 ok).2.2, ?_⟩
    unfold Event.advance
    cases run : x.execute foreign s with
    | error => exact prior.2
    | ok pair =>
      obtain ⟨_, post⟩ := pair
      have pre : P ((x.before s).stores x.address) := by
        rw [Event.before, state_stores]
        exact prior.2
      exact Stores.Preserves.call (ctx := x.ctx foreign) (data := x.tx.data)
        (law x.address x.endpoint x.registered) ⟨rfl, rfl, ⟨x.depth, rfl⟩, ok.allowed⟩ pre run

/-- Every prefix satisfies the business property and each billed call
stays inside its own budget. Reverted calls count toward the total. -/
theorem Preserves.history (law : net.Preserves foreign allow P)
    (closed : net.Closed used domain)
    (installed : net.RepresentsAll used first.stores first.world) (initial : P first.stores)
    {xs : List (Event net)} {last : Position}
    (run : (net.system used domain foreign allow first).Run first xs last) :
    net.RepresentsAll used last.stores last.world ∧ P last.stores ∧
    (∀ x ∈ xs, x.budget.Holds 0 x.receipt.events) ∧
    (xs.map fun x => x.receipt.gasUsed).sum ≤ (xs.map Event.ceiling).sum := by
  have inv := law.invariant closed installed initial
  have state := inv.holds (s := first) rfl run
  refine ⟨state.1, state.2, ?_⟩
  suffices costs : ∀ {s t : Position} {es : List (Event net)},
      (net.system used domain foreign allow first).Run s es t →
      net.RepresentsAll used s.stores s.world →
      (∀ x ∈ es, x.budget.Holds 0 x.receipt.events) ∧
      (es.map fun x => x.receipt.gasUsed).sum ≤ (es.map Event.ceiling).sum from
    costs run installed
  intro s t es trace pre
  induction trace with
  | nil => exact ⟨by simp, Nat.le_refl _⟩
  | @cons s x t es u step _ ih =>
    obtain ⟨ok, rfl⟩ := step
    obtain ⟨_, head, post⟩ := Event.sound closed pre ok
    obtain ⟨rest, costs⟩ := ih post
    refine ⟨?_, Nat.add_le_add (x.receipt.budget head).1 costs⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact head
    · exact rest y mem

end Omegyu.Compile.Network
