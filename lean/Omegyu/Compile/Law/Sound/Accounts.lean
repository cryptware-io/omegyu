import Omegyu.Compile.Resources.Network
import Omegyu.Logic.World

/-!
# One account relation across frames

Each registered address has one storage footprint for the whole execution.
A call changes which account is local to the IR. It does not change what
the other accounts mean. The two directions of `focus_iff` let a caller
use the child's postcondition even if the child called it back.
-/

namespace Omegyu.Compile.Network

/-- Everything about an account except its balance, which the common
model already relates and a transfer can change. -/
structure Snapshot where
  code : ByteArray
  nonce : BitVec 64
  storage : U256 → U256
  transient : U256 → U256
  logs : List Ir.Log

/-- Foreign protocols can describe their own state representations.
A direct credit must preserve the relation. -/
structure External where
  rel : Address → Account → Snapshot → Prop
  credit : ∀ a src actual, rel a src actual → ∀ balance, rel a {src with balance} actual

def External.code (p : Address → ByteArray → Prop) : External :=
  ⟨fun a _ image => p a image.code, fun _ _ _ h _ => h⟩

structure Domain where
  slots : Address → Slot.Footprint
  external : External := .code (fun _ _ => True)

variable {calls : Calls} (net : Network calls) (used : Domain)
  {self target a : Address} {m : Ir.Machine} {s : State} {w : Evm.World}
  {e : Endpoint calls}

/-- The registry names entire installed images, including immutables. -/
def Loaded (w : Evm.World) : Prop :=
  ∀ a e, net.lookup a = some e → (w.account a).code = e.code ∧ e.code.size < 2^256

/-- IR view of the account with the events of this address, most recent first. -/
def focus (w : Evm.World) (a : Address) : Ir.Machine :=
  { world := w, balance := (w.account a).balance
    storage := w.sload a, transient := w.tload a
    logs := ((w.logs.toList.filter (·.address == a)).map
      fun l => (⟨l.topics, l.data⟩ : Ir.Log)).reverse }

def snapshot (w : Evm.World) (a : Address) : Snapshot :=
  ⟨(w.account a).code, (w.account a).nonce, w.sload a, w.tload a, (focus w a).logs⟩

/-- Only registered accounts have a prescribed storage representation.
Unregistered accounts use the external protocol relation. -/
structure Describes (a : Address) (src : Account) (w : Evm.World) : Prop where
  balance : src.balance = (w.account a).balance
  external : net.lookup a = none → used.external.rel a src (snapshot w a)
  localState : ∀ e, net.lookup a = some e →
    (w.account a).nonce = src.nonce ∧
    (focus w a).logs = src.logs.map (fun l => ⟨l.topics, l.data⟩) ∧
    Sim.Canonical e.contract.layout { toAccount := src } ∧
    Sim.Kept e.contract.layout (used.slots a) { toAccount := src } (focus w a)

structure Realizes (owner : Address) (s : State) (w : Evm.World) : Prop where
  loaded : net.Loaded w
  accounts : ∀ a, net.Describes used a (s.account owner a) w

variable {net used}

private theorem Loaded.move {v : Evm.World} (h : net.Loaded w)
    (code : ∀ a, (v.account a).code = (w.account a).code) : net.Loaded v :=
  fun a e found => ⟨(code a).trans (h a e found).1, (h a e found).2⟩

private theorem Describes.move {v : Evm.World} {src dst : Account}
    (h : net.Describes used a src w)
    (balance : dst.balance = (v.account a).balance)
    (nonce : (v.account a).nonce = (w.account a).nonce)
    (code : (v.account a).code = (w.account a).code)
    (logs : (focus v a).logs = (focus w a).logs)
    (slots : v.sload a = w.sload a) (temp : v.tload a = w.tload a)
    (fields : dst = { src with balance := dst.balance }) :
    net.Describes used a dst v := by
  refine ⟨balance, ?_, ?_⟩
  · intro outside
    rw [fields, show snapshot v a = snapshot w a by simp only [snapshot, code, nonce, slots, temp, logs]]
    exact used.external.credit _ _ _ (h.external outside) _
  intro e found
  obtain ⟨n, events, ok, store⟩ := h.localState e found
  rw [fields]
  refine ⟨nonce.trans n, logs.trans events, ?_, ?_⟩
  · intro p mem path τ direct
    have valid := ok p mem path τ direct
    cases reg : p.decl.region <;> rw [reg] at valid <;> exact valid
  · intro p mem path τ direct t x cell tracked
    have same : Sim.region (focus v a) p.decl.region =
        Sim.region (focus w a) p.decl.region := by
      cases p.decl.region
      · exact slots
      · exact temp
    rw [same]
    apply store p mem path τ direct t x _ tracked
    cases reg : p.decl.region <;> rw [reg] at cell <;> exact cell

/-- Other accounts are observed through the IR snapshot. The active
account's code is in the snapshot too, enabling calls back to it. -/
def models (net : Network calls) (used : Domain)
    (owner : Address) : Sim.Models owner where
  rel o w := net.Loaded w ∧ ∀ a, a ≠ owner → net.Describes used a (o a) w
  balance _ _ h a ne := (h.2 a ne).balance
  credit := by
    intro o w a amount _ h
    have accounts (b : Address) : ((w.credit a amount).account b).storage =
        (w.account b).storage ∧ ((w.credit a amount).account b).nonce =
        (w.account b).nonce ∧ ((w.credit a amount).account b).code = (w.account b).code := by
      by_cases same : a = b <;> simp [Evm.World.credit, Evm.World.account_insert, same]
    refine ⟨h.1.move (fun b => (accounts b).2.2), ?_⟩
    intro b other
    apply (h.2 b other).move _ (accounts b).2.1 (accounts b).2.2 rfl
      (by funext k; simp only [Evm.World.sload, (accounts b).1]) rfl
    · by_cases same : b = a <;> simp [same]
    · by_cases same : a = b
      · subst b
        simp [Evm.World.credit, Evm.World.account_insert, (h.2 a other).balance]
      · simp [Evm.World.credit, Evm.World.account_insert, same, Ne.symm same, (h.2 b other).balance]

theorem Realizes.enter (h : net.Realizes used self s w) (target : Address) :
    net.Realizes used target (s.enter self target) w :=
  ⟨h.loaded, fun a => by rw [State.account_enter]; exact h.accounts a⟩

private theorem events_other (mir : Emit.Mirrors self m w) (ne : a ≠ self) :
    (focus w a).logs = (focus m.world a).logs := by
  have keep : (fun l : Evm.Log => l.address == a && l.address != self) =
      (fun l => l.address == a) := by
    funext l
    by_cases same : l.address = a <;> simp [same, ne]
  have eq := congrArg (List.filter (fun l : Evm.Log => l.address == a)) (Emit.Mirrors.logsOf mir)
  simp only [List.filter_filter, keep] at eq
  simp only [focus, eq]

private theorem describes_other {src : Account} (mir : Emit.Mirrors self m w) (ne : a ≠ self) :
    net.Describes used a src w ↔ net.Describes used a src m.world := by
  have funds := Emit.Mirrors.balance mir a
  simp only [Ir.Machine.holds, ne, ↓reduceIte] at funds
  have events := events_other mir ne
  have slots := funext (Emit.Mirrors.storageOf mir a ne)
  have temp := funext (Emit.Mirrors.transientOf mir a ne)
  exact ⟨fun h => h.move (h.balance.trans funds) (Emit.Mirrors.nonce mir a).symm
            (Emit.Mirrors.code mir a).symm events.symm
            slots.symm temp.symm rfl,
         fun h => h.move (h.balance.trans funds.symm) (Emit.Mirrors.nonce mir a)
            (Emit.Mirrors.code mir a) events slots temp rfl⟩

private theorem local_iff (found : net.lookup self = some e) (mir : Emit.Mirrors self m w) :
    net.Describes used self s.toAccount w ↔
      Sim.Kept e.contract.layout (used.slots self) s m ∧ Sim.Canonical e.contract.layout s ∧
      m.balance = s.balance ∧ m.logs = s.logs.map (fun l => ⟨l.topics, l.data⟩) ∧
      (m.world.account self).nonce = s.nonce := by
  have funds := Emit.Mirrors.balance mir self
  simp only [Ir.Machine.holds, ↓reduceIte] at funds
  have events : (focus w self).logs = m.logs := by
    simp only [focus, Emit.Mirrors.logs mir, List.reverse_reverse]
  have slots (r : Region) : Sim.region (focus w self) r = Sim.region m r := by
    cases r
    · exact funext (Emit.Mirrors.storage mir)
    · exact funext (Emit.Mirrors.transient mir)
  have source (r : Region) : State.region { toAccount := s.toAccount } r = s.region r := by
    cases r <;> rfl
  have same : Sim.Canonical e.contract.layout { toAccount := s.toAccount } ↔
      Sim.Canonical e.contract.layout s := by
    simp only [Sim.Canonical, State.read, Sim.stored, source]
  have store : Sim.Kept e.contract.layout (used.slots self) { toAccount := s.toAccount } (focus w self) ↔
      Sim.Kept e.contract.layout (used.slots self) s m := by
    simp only [Sim.Kept, State.read, source, slots]
  constructor
  · intro h
    obtain ⟨n, logs, valid, kept⟩ := h.localState e found
    exact ⟨store.mp kept, same.mp valid, (h.balance.trans funds).symm,
      events.symm.trans logs, (Emit.Mirrors.nonce mir self).symm.trans n⟩
  · rintro ⟨kept, valid, bal, logs, n⟩
    refine ⟨(funds.trans bal).symm, by simp [found], ?_⟩
    intro endpoint hit
    cases Option.some.inj (found.symm.trans hit)
    exact ⟨(Emit.Mirrors.nonce mir self).trans n, events.trans logs, same.mpr valid, store.mpr kept⟩

/-- The active frame can be changed without weakening the representation
of an inactive frame, including the frame of a suspended caller. -/
theorem focus_iff (found : net.lookup self = some e) (mir : Emit.Mirrors self m w) :
    net.Realizes used self s w ↔
      Sim.World e.contract.layout (used.slots self) (net.models used self) s m := by
  constructor
  · intro h
    have localAccount := h.accounts self
    rw [State.account_self] at localAccount
    obtain ⟨kept, valid, funds, logs, n⟩ := (local_iff found mir).mp localAccount
    refine ⟨kept, valid, funds,
      ⟨h.loaded.move (fun a => (Emit.Mirrors.code mir a).symm), ?_⟩, logs, n⟩
    intro a ne
    apply (describes_other mir ne).mp
    simpa only [State.account, ne, ↓reduceIte] using h.accounts a
  · intro h
    obtain ⟨loaded, rest⟩ := h.others
    refine ⟨loaded.move (Emit.Mirrors.code mir), ?_⟩
    intro a
    by_cases same : a = self
    · subst a
      rw [State.account_self]
      exact (local_iff found mir).mpr ⟨h.kept, h.canonical, h.balance, h.logs, h.nonce⟩
    · simp only [State.account, same, ↓reduceIte]
      exact (describes_other mir same).mpr (rest a same)

theorem Loaded.present (h : net.Loaded w) (found : net.lookup self = some e) :
    w.accounts.contains self = true := by
  rw [Std.TreeMap.contains_iff_mem]
  apply Classical.byContradiction
  intro absent
  have nonempty := e.code_nonempty
  rw [← (h _ _ found).1, Evm.World.account, Std.TreeMap.getD_eq_getD_getElem?,
    Std.TreeMap.getElem?_eq_none absent] at nonempty
  exact nonempty rfl

theorem focus_mirrors (present : w.accounts.contains self = true) :
    Emit.Mirrors self (focus w self) w := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_, fun _ => rfl, fun _ => rfl, ?_,
    fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, ?_⟩
  · intro a
    by_cases same : a = self <;> simp [Ir.Machine.holds, focus, same]
  · intro a
    by_cases same : a = self <;> simp [focus, same, present]
  · simp only [focus, List.reverse_reverse]

theorem represents_iff (found : net.lookup self = some e) :
    Represents e.contract (used.slots self) (net.models used self) s w ↔ net.Realizes used self s w := by
  constructor
  · rintro ⟨m, localWorld, mir⟩
    exact (focus_iff found mir).mpr localWorld
  · intro h
    have mir := focus_mirrors (h.loaded.present found)
    exact ⟨_, (focus_iff found mir).mp h, mir⟩

end Omegyu.Compile.Network
