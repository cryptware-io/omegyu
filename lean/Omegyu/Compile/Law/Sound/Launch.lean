import Omegyu.Compile.Law.Sound.Protocol

/-!
# Deploy into a network

A creation transaction runs against all earlier installations. Register
the new endpoint only after the constructor succeeds and its immutable
words match. The next position includes the constructor's child effects.

With passing controls, reusing an occupied address broke `opening`.
Using the rollback world broke `install`. Starting every account from
the target's store broke `Launch.sound`.
-/

namespace Omegyu.Compile.Network

open Evm.Gas

variable {calls : Calls} {net : Network calls} {used : Domain} {addr : Address}
  {e : Endpoint calls} {w start : Evm.World} {stores : Stores}
  {b : Evm.Block} {t : Envelope} {r : Receipt t}

/-- Paying for deployment and preparing the new account keep the other
installations and their stores. -/
theorem RepresentsAll.opening (pre : net.RepresentsAll used stores w)
    (free : net.lookup (t.target w) = none)
    (opened : Deployment.Opens t b w r.rollback start) :
    net.RepresentsAll used stores start := by
  apply pre.move
  intro a ep hit
  have ne : t.target w ≠ a := by intro eq; rw [eq, hit] at free; contradiction
  have reserve : Resident.Preserved a w (t.prepaid b w) := by
    constructor <;> simp only [Envelope.prepaid, Evm.World.account,
      Std.TreeMap.getD_insert, Std.LawfulEqCmp.compare_eq_iff_eq] <;> split
    all_goals first | rfl | subst a; rfl
  generalize eq : r.rollback = rollback at opened
  simp only [Deployment.Opens, Evm.World.beginCreation] at opened
  repeat' first | contradiction | split at opened
  rename_i paid moved _
  cases opened
  refine reserve.trans (.trans ?_ ((Resident.Preserved.transfer moved).trans ?_))
  · constructor <;> simp only [Evm.World.bump, Evm.World.account_insert] <;> split
    all_goals first | rfl | subst a; rfl
  · constructor <;> simp [Evm.World.newborn, Evm.World.account_insert, ne]

/-- The compiler's representation of the constructor's final frame
covers the new account and every previously registered account. -/
theorem RepresentsAll.install {post : State}
    (done : Deployment.Settled e.contract e.image.program (used.slots addr)
      (net.models used addr) r (.ok post))
    (words : post.immutables = e.words) (size : e.code.size < 2^256)
    (live : Retained r addr)
    (retained : ∀ a ep, net.lookup a = some ep → Retained r a) :
    (net.install addr e).RepresentsAll used (post.stores addr) r.settled := by
  obtain ⟨after, _, _, rep, code, final⟩ := done
  rw [words] at code final
  have owner := rep.persistent
  obtain ⟨m, model, mir⟩ := rep
  refine RepresentsAll.settle ?_ final ?_
  · constructor
    · intro a ep hit
      rw [lookup_install] at hit
      split at hit
      · rename_i eq
        subst a
        cases hit
        exact ⟨code.account.code, size⟩
      · rename_i ne
        obtain ⟨known, bound⟩ := model.others.1 a ep hit
        refine ⟨?_, bound⟩
        simp only [Evm.World.installCode, Evm.World.account_insert, ne, ↓reduceIte]
        exact (Emit.Mirrors.code mir a).trans known
    · intro a ep hit
      rw [lookup_install] at hit
      split at hit
      · rename_i eq
        subst a
        cases hit
        rw [State.stores_self]
        exact owner.move (by simp [Evm.World.installCode, Evm.World.account_insert])
      · rename_i ne
        have valid := (describes_other mir (Ne.symm ne)).mpr (model.others.2 a (Ne.symm ne))
        obtain ⟨_, _, canonical, kept⟩ := valid.localState ep hit
        rw [State.stores_other _ (Ne.symm ne)]
        exact (Persistent.of_frame (w := after) (addr := a) canonical kept (fun _ => rfl)).move
          (by simp [Evm.World.installCode, Evm.World.account_insert, ne])
  · intro a ep hit
    rw [lookup_install] at hit
    split at hit
    · rename_i eq
      exact eq ▸ live
    · exact retained a ep hit

/-- A deployment input and its billed receipt. -/
structure Launch where
  block : Evm.Block
  tx : Envelope
  receipt : Receipt tx
  args : ByteArray
  depth : Nat := 1024

namespace Launch

variable {c : Contract} {caps fuel share} {foreign : World} {first : Position}
  {release : Certified c caps calls fuel share} (x : Launch)

def ctx (net : Network calls) (foreign : World) (addr : Address) : Context :=
  invocation x.tx x.block addr ((net.source foreign).oracle x.depth)

def before (net : Network calls) (stores : Stores) (start : Evm.World) (addr : Address) : State :=
  { storage := fun _ => 0, balance := (start.account addr).balance,
    nonce := (start.account addr).nonce, others := net.account stores start }

def advance (addr : Address) (post : State) : Position :=
  ⟨x.receipt.settled, post.stores addr⟩

structure Admitted (net : Network calls) (used : Domain) (foreign : World)
    (first : Position) (addr : Address) (release : Certified c caps calls fuel share) : Prop where
  creation : x.tx.to = none
  target : x.tx.target first.world = addr
  free : net.lookup addr = none
  payload : x.tx.data = release.build.program.creation ++ x.args
  ordinary : addr ∉ Evm.Fork.prague.system.precompiles
  billed : transact calls.oracle x.tx x.block first.world = .ok x.receipt
  separates : Hash.Separates keccakWords (used.slots addr) c.layout
  input : ∀ start, Deployment.Opens x.tx x.block first.world x.receipt.rollback start →
    release.creation.Funded x.block first.world x.receipt start ∧
    (∀ a, net.lookup a = none →
      used.external.rel a (net.account first.stores start a) (snapshot start a)) ∧
    c.CtorCovered (used.slots addr) (x.ctx net foreign addr) (net.models used addr)
      (machineChildren x.block (Deployment.message x.tx first.world)) x.args
      (before net first.stores start addr)
  success : x.receipt.success = true
  live : Retained x.receipt addr
  retained : ∀ a ep, net.lookup a = some ep → Retained x.receipt a

variable {x}

/-- Derive the source constructor execution, its resource bound and
the starting state for the enlarged network from one billed creation. -/
theorem sound (prior : net.RepresentsAll used first.stores first.world)
    (ok : x.Admitted net used foreign first addr release) :
    Deployment.Holds release.deployment x.receipt ∧
    ∃ s post, s.storage = (fun _ => 0) ∧ (∀ a, (s.others a).storage = first.stores a) ∧
      c.deploy (x.ctx net foreign addr) x.args s = .ok post ∧
      ∀ value, let ep := release.endpoint value
               post.immutables = ep.words → ep.code.size < 2^256 →
               (net.install addr ep).RepresentsAll used (x.advance addr post).stores x.receipt.settled := by
  have target := ok.target
  subst addr
  rcases Deployment.opening ok.creation ok.billed with refused | ⟨start, opened⟩
  · exact absurd ok.success (by rw [refused.failed]; decide)
  obtain ⟨funded, outside, covered⟩ := ok.input start opened
  obtain ⟨fresh, empty⟩ := opened.initial (c := c) (used := used.slots (x.tx.target first.world))
  have current := (prior.opening ok.free opened).realizes fresh outside
  let other : Outside (x.tx.target first.world) start :=
    ⟨net.models used _, net.account first.stores start,
      current.loaded, fun a ne => by
        simpa only [state, State.account, ne, ↓reduceIte] using current.accounts a⟩
  obtain ⟨_, budget, _, settled⟩ := Deployment.metered release.build.compiled ok.creation
    ok.payload ok.billed opened release.creation.estimated release.creation.fits funded.enough
    release.creation.capacity ok.separates (empty.entry fresh other []) covered funded.children
  have follows := Lifetime.follows (build := release.build) ok.ordinary ok.separates settled
  refine ⟨budget, other.state (fun _ => 0) [], ?_⟩
  cases run : c.deploy (x.ctx net foreign (x.tx.target first.world)) x.args
      (other.state (fun _ => 0) []) with
  | error f =>
    unfold ctx at run
    rw [run] at follows
    exact absurd ok.success (by rw [show x.receipt.success = false from follows]; decide)
  | ok post =>
    unfold ctx at run
    rw [run] at settled
    exact ⟨post, rfl, fun _ => rfl, rfl, fun _ words size =>
      RepresentsAll.install settled words size ok.live ok.retained⟩

end Launch
end Omegyu.Compile.Network
