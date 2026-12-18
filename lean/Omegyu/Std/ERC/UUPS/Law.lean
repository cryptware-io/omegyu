import Omegyu.Std.ERC.UUPS
import Omegyu.Std.ERC.ERC1967Proxy.Law
import Omegyu.Std.Security.Initializable.Law
import Omegyu.Logic.Abi
import Omegyu.Logic.Handler

/-!
# Upgrade and initial ownership laws

Changing the candidate's code after review, lying about the UUID or
abusing migration authority is outside the trust model. The accepted
response comes from a zero-value static query of the actual candidate.

In isolated runs with passing controls, returning a constant UUID or
changing the version broke `routes`. Changing the version also broke
`version`. Inverting the direct-call check broke `direct`. Recording the
caller, accepting live accounts or inverting the active implementation
test broke `initialized`. Removing the owner check, reversing the UUID
check, querying self or installing self broke `authorized`. Making the
claims shareable broke `reservations`. Checking a prior layout against
itself broke `Revision.stable`. On the versioned implementation, recording
the caller broke `initialized` again. Omitting the active-proxy check or
using unrestricted authority broke `migrated`. Omitting the version
reservation broke `reservations`. Skipping the custom hook or checking
the caller as candidate broke `checked` with a passing control.
-/

namespace Omegyu.Std.UUPS

open Dsl

def location := Roles.Roots.ownership.place
def addressOf (c : Context) : Address := Ty.address.decode c.immutables

def Delegated (c : Context) (s : State) : Prop :=
  c.self ≠ addressOf c ∧ ERC1967Proxy.active s = addressOf c

def supportsSlot (c : Context) (s : State) (a : Address) : Prop :=
  let sig := IERC1822Proxiable.proxiableUUID.sig
  ∃ out post, c.oracle.respond c.toEnv ⟨a, 0, .method sig []⟩ s = .ok (out, post) ∧
    received sig.result out = .ok uuid

variable (c : Context) (s : State)

theorem routes : module.methods =
    [{ IInitializeOwner.«initialize».sig.implement init with claims },
     IERC1822Proxiable.proxiableUUID.sig.implement proxiableUUID,
     IUUPS.UPGRADE_INTERFACE_VERSION.sig.implement (pure (text "5.0.0")),
     IUUPS.upgradeToAndCall.sig.implement (upgrade byOwner)] ++
    (Ownable.module roles.ownership).methods := rfl

theorem version :
    (module.handler IUUPS.UPGRADE_INTERFACE_VERSION.sig).run c s = .ok ("5.0.0".toUTF8.toList, s) := rfl

theorem direct :
    (module.handler IERC1822Proxiable.proxiableUUID.sig).run c s = if c.self = addressOf c then .ok (uuid, s)
      else .error (.error Error.UUPSUnauthorizedCallContext.decl []) := by
  change (IERC1822Proxiable.proxiableUUID.sig.implement proxiableUUID).call () _ _ = _
  simp [evm_simp, proxiableUUID, immutable, addressOf]
  rfl

theorem initialized (admin : Address) (post : State) (fresh : s.get location.snd = 0)
    (ok : (module.handler IInitializeOwner.«initialize».sig).run admin c s = .ok ((), post)) :
    Delegated c s ∧ c.oracle.hasCode c.self (s.account c.self c.self) = false ∧
    admin ≠ 0 ∧ s.get Initializable.version.place = 0 ∧ post.get Initializable.version.place = 1 ∧
    post.get location.fst = admin ∧ post.get location.snd = 0 ∧
    post.logs = ⟨Initializable.Event.Initialized.decl, (1, ())⟩ ::
      ⟨Ownable.Event.OwnershipTransferred.decl, (0, admin, ())⟩ :: s.logs ∧
    ∀ {τ} (q : Place (.value τ)), ¬q.Within location →
      ¬q.Within Initializable.version.place → post.get q = s.get q := by
  change (init (.var admin)).toUnit.run c s = .ok ((), post) at ok
  simp [evm_simp, init, onlyProxy, immutable] at ok
  obtain ⟨⟨apart, active⟩, ⟨⟩, done⟩ := ok
  obtain ⟨freshCode, zero, mid, ran, rfl⟩ := Initializable.began done
  simp [evm_simp, Ownable.init, roles] at ran
  obtain ⟨valid, rfl⟩ := ran
  refine ⟨⟨apart, active⟩, freshCode, valid, zero, Initializable.completed_version _ _,
    ?_, ?_, rfl, ?_⟩
  · simp [Initializable.completed, Initializable.version, location, evm_simp]
  · simpa [Initializable.completed, Initializable.version, location, evm_simp] using fresh
  · intro τ q outside other
    have ne := Place.ne_of_not_within outside [.fst]
    have nv := Place.ne_of_not_within other []
    rcases ne with h | h | h <;> rcases nv with j | j | j <;>
      simp [Initializable.version, location, evm_simp] at h j <;>
      simp [Initializable.completed, Initializable.version, evm_simp, h, j]

theorem migrated (m : Initializable.Migration) (body : Stmt Ty.denote .unit) (post : State)
    (ok : (transition m body).toUnit.run c s = .ok ((), post)) :
    Delegated c s ∧ Ownable.entitled c.caller (s.get location.fst) ∧
    s.get Initializable.version.place = m.prior.setWidth 256 ∧
    post.get Initializable.version.place = m.next.setWidth 256 ∧
    ∃ mid, body.run c (s.set Initializable.version.place Initializable.busy) = .ok ((), mid) ∧
      post = Initializable.completed mid m.next := by
  simp [evm_simp, transition, onlyProxy, immutable] at ok
  obtain ⟨⟨apart, active⟩, ⟨⟩, ran⟩ := ok
  obtain ⟨auth, prior, next, _, done⟩ := Initializable.advanced m _ ran
  refine ⟨⟨apart, active⟩, ?_, prior, next, done⟩
  simpa [location, roles, evm_simp] using (Authority.owner_allows roles.ownership c s).mp auth

section
attribute [-evm_simp] received

theorem checked (authorizeUpgrade : Action [Address] Unit) (a : Address) (data : Bytes)
    (post : State) (small : data.length < 2 ^ 256)
    (ok : ((upgrades authorizeUpgrade).handler IUUPS.upgradeToAndCall.sig).run a data c s = .ok ((), post)) :
    Delegated c s ∧ ∃ prior, (authorizeUpgrade (.var a)).toUnit.run c s = .ok ((), prior) ∧
    supportsSlot c prior a ∧
    c.oracle.hasCode a (prior.account c.self a) ∧ ERC1967Proxy.active post = a ∧
    ((data = [] ∧ c.callvalue = 0 ∧ post = ERC1967Proxy.upgraded prior a) ∨
      (data ≠ [] ∧ ERC1967Proxy.migrated c prior a data = .ok post)) := by
  change (IUUPS.upgradeToAndCall.sig.implement (upgrade authorizeUpgrade)).call (a, data, ()) c s = _ at ok
  have ok := Method.call_ok ok
  simp [evm_simp, upgrade, onlyProxy, immutable] at ok
  split at ok <;> simp [evm_simp] at ok
  split at ok <;> try contradiction
  obtain ⟨⟨_, before⟩, allowed, rest⟩ := (Except.bind_eq_ok _ _ _).mp ok
  dsimp only at allowed rest
  refine ⟨⟨by assumption, by assumption⟩, before, allowed, ?_⟩
  obtain ⟨⟨out, after⟩, answer, next⟩ := (Except.bind_eq_ok _ _ _).mp rest
  obtain ⟨key, decoded, ran⟩ := (Except.bind_eq_ok _ _ _).mp next
  by_cases right : key = uuid
  case neg => rw [ite_eq_right right] at ran; contradiction
  rw [ite_eq_left right] at ran
  subst key
  obtain ⟨⟨_, final⟩, done, eq⟩ := (Except.bind_eq_ok _ _ _).mp ran
  cases eq
  exact ⟨⟨out, after, answer, decoded⟩, ERC1967Proxy.installed c before a data _ small done⟩

theorem authorized (a : Address) (data : Bytes) (post : State) (small : data.length < 2 ^ 256)
    (ok : (module.handler IUUPS.upgradeToAndCall.sig).run a data c s = .ok ((), post)) :
    Delegated c s ∧ Ownable.entitled c.caller (s.get location.fst) ∧ supportsSlot c s a ∧
    c.oracle.hasCode a (s.account c.self a) ∧ ERC1967Proxy.active post = a ∧
    ((data = [] ∧ c.callvalue = 0 ∧ post = ERC1967Proxy.upgraded s a) ∨
      (data ≠ [] ∧ ERC1967Proxy.migrated c s a data = .ok post)) := by
  obtain ⟨active, prior, allowed, done⟩ := checked c s byOwner a data post small ok
  unfold byOwner Code.toUnit at allowed
  rw [Ownable.onlyOwner_run] at allowed
  simp [evm_simp, roles] at allowed
  by_cases entitled : Ownable.entitled c.caller (s.get location.fst)
  all_goals simp [location, evm_simp] at entitled
  all_goals simp [entitled] at allowed
  subst prior
  exact ⟨active, entitled, done⟩

end

private theorem base (l : Layout) (p : Placed) (h : p ∈ l.placed) :
    l.base? p.decl = some p.base := by
  have named := l.named
  unfold Layout.base?
  generalize l.placed = ps at *
  induction ps with
  | nil => cases h
  | cons a ps ih =>
    rcases List.pairwise_cons.mp named with ⟨head, tail⟩
    rcases List.mem_cons.mp h with eq | mem
    · subst a; simp
    · have distinct : a.decl ≠ p.decl := by
        intro same
        have ne := head p mem
        unfold Placed.Distinct FieldDecl.Distinct at ne
        simp [same] at ne
      simp [distinct, ih mem tail]

theorem Revision.stable {prior : Contract} (r : Revision prior) (p : Placed)
    (h : p ∈ prior.layout.placed) :
    prior.layout.base? p.decl = some p.base ∧ r.contract.layout.base? p.decl = some p.base :=
  ⟨base _ p h, base _ p (r.preserves p h)⟩

theorem reservations :
    claims = [reserve ERC1967Proxy.Slots.Roots.implementation.decl,
      reserve Roles.Roots.ownership.decl, reserve Initializable.version.decl] ∧
    ∀ r, (reserve r).single = true ∧
      ∀ {τ} (st : Stmt Ty.denote τ), ¬(reserve r).initial st ∧
        ((reserve r).entry st ↔ Stmt.Protected r Access st) :=
  ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨fun h => h, Iff.rfl⟩⟩⟩

end Omegyu.Std.UUPS
