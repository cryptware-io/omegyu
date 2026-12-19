import Omegyu.Lang.Call
import Omegyu.Std.ERC.ERC1967Proxy
import Omegyu.Std.Security.Initializable

/-!
# UUPS implementations with an application-selected upgrade check

`UUPS.custom` accepts a part to set up behind the proxy and a check on the
proposed implementation. It installs no ownership methods of its own.

`UUPS.owned "Name" methods layout` installs two-step ownership and the
UUPS v5 upgrade interface. The initial owner is accepted only during
proxy construction. Use `UUPS.onlyOwner` for application-specific
privileged actions.

The implementation records its own address in code, as a `UUPS.Self`.
The record has a name of its own, so a module written for another
contract's installed address cannot run here and read this one. Code that
migrates is an implementation's own: `Impl.Given UUPS.Self`.
-/

namespace Omegyu.Std

open Dsl

structure IUUPS where
  UPGRADE_INTERFACE_VERSION : View String
  upgradeToAndCall (newImplementation : Address) (data : Bytes) : Payable Unit
  deriving Interface

structure IInitializeOwner where
  «initialize» (initialOwner : Address) : Call Unit
  deriving Interface

namespace UUPS

inductive Error where
  | UUPSUnauthorizedCallContext
  | UUPSUnsupportedProxiableUUID (slot : Bytes32)
  deriving Errors

def uuid : U256 := BitVec.ofNat 256 ERC1967Proxy.slot

structure Roles where
  ownership : AtNamespace "Omegyu.Std.UUPS.ownership" Ownable.State
  deriving Storage

def layout : Layout :=
  (ERC1967Proxy.Slots.layout.append Roles.layout).append
    (Layout.For.namespaced [Initializable.version.decl]).layout

def roles := @Roles.store

/-- What an implementation installs: its own address, which tells a call
through a proxy from a call to the implementation itself. -/
structure Self where
  address : Address
  deriving Value

def identify : Constructor [] Self := do
  return .mk self

def onlyOwner : Action [] Unit := Code.block (Ownable.onlyOwner roles.ownership)

def onlyProxy : Action.Given Self [] Unit := do
  let here ← immutable
  let installed ← ERC1967Proxy.Slots.store.implementation.load
  require self != here.address && installed == here.address else
    Error.revert .UUPSUnauthorizedCallContext

def init : IInitializeOwner.«initialize».Handler.Given Self := fun owner => do
  onlyProxy
  Code.block (Initializable.start (Ownable.init roles.ownership owner).toUnit)

def transition (m : Initializable.Migration) {V} (body : Stmt V Self .unit) :
    Code V Self Unit := do
  onlyProxy
  Code.block (Initializable.migrate m (.owner roles.ownership) body)

/-- The active proxy's current owner may run this transition once. -/
def migrate (m : Initializable.Migration) {V} (action : Code V Self Unit) : Code V Self Unit :=
  transition m action.toUnit

def proxiableUUID : IERC1822Proxiable.proxiableUUID.Handler.Given Self := do
  let here ← immutable
  require self == here.address else Error.revert .UUPSUnauthorizedCallContext
  return .const uuid

def byOwner : Action [Address] Unit := fun _ => Ownable.onlyOwner roles.ownership

def upgrade (authorizeUpgrade : Action [Address] Unit) :
    IUUPS.upgradeToAndCall.Handler.Given Self := fun target data => do
  onlyProxy
  Code.block (authorizeUpgrade target)
  let key ← (IERC1822Proxiable.Handle.mk target).proxiableUUID
  require key == .const uuid else Error.revert (.UUPSUnsupportedProxiableUUID key)
  Code.block (ERC1967Proxy.install target data)

/-- Only a full, authorized upgrade can delegate or write the slot.
Implementation-specific writes may not bypass two-step ownership. -/
inductive Access : Permission where
  | setup (a : Expr Ty.denote .address) : Access (init a).toUnit
  | change (a : Expr Ty.denote .address) (data : Expr Ty.denote .bytes) :
    Access (upgrade byOwner a data).toUnit
  | evolve (m : Initializable.Migration) (body : Stmt Ty.denote Self .unit) :
    Stmt.Private Initializable.version.decl body →
    Stmt.Private ERC1967Proxy.Slots.Roots.implementation.decl body →
    Stmt.Private Roles.Roots.ownership.decl body →
    Access (transition m body).toUnit
  | guard {ι : Operand} :
    Access (Ownable.onlyOwner (ι := ι) roles.ownership (V := Ty.denote)).toUnit
  | owner {ι : Operand} :
    Access ((roles (V := Ty.denote)).ownership.owner.load (ι := ι)).toStmt
  | pending {ι : Operand} :
    Access ((roles (V := Ty.denote)).ownership.pendingOwner.load (ι := ι)).toStmt
  | nominate {ι : Operand} (a : Expr Ty.denote .address) :
    Access (Ownable.transferOwnership (ι := ι) roles.ownership a).toUnit
  | accept {ι : Operand} :
    Access (Ownable.acceptOwnership (ι := ι) (V := Ty.denote) roles.ownership).toUnit
  | renounce {ι : Operand} :
    Access (Ownable.renounceOwnership (ι := ι) (V := Ty.denote) roles.ownership).toUnit

def reserve (root : FieldDecl) : Reservation :=
  { root, entry := Stmt.Protected root Access }

def claims : List Reservation :=
  [reserve ERC1967Proxy.Slots.Roots.implementation.decl, reserve Roles.Roots.ownership.decl,
    reserve Initializable.version.decl]

def upgrades (authorizeUpgrade : Action [Address] Unit) : Module Self :=
  { methods := [
      IERC1822Proxiable.proxiableUUID.sig.implement proxiableUUID,
      IUUPS.UPGRADE_INTERFACE_VERSION.sig.implement (pure (text "5.0.0")),
      IUUPS.upgradeToAndCall.sig.implement (upgrade authorizeUpgrade)]
    interfaces := [IERC1822Proxiable.interface, IUUPS.interface] }

def module : Module Self :=
  { methods := [{ IInitializeOwner.«initialize».sig.implement init with claims }]
    interfaces := [IInitializeOwner.interface] } ++
    upgrades byOwner ++ Ownable.module roles.ownership

def request (admin : Address) : Request :=
  let sig := IInitializeOwner.«initialize».sig
  .method sig (Values.encode sig.params (admin, ()))

def initializer (admin : Address) : ByteArray := (request admin).data

/-- An implementation with two-step ownership and some methods of its
application, as a part: its constructor records the implementation's own
address. -/
def implementation (app : Module Self) : Part [] Self := (module ++ app).behind identify

def owned (name : String) (app : Module Self) (fields : Layout := .empty)
    (apart : Layout.ApartFrom layout.placed fields.placed := by derived decide +kernel)
    (distinct : Layout.DistinctFrom layout.placed fields.placed := by derived decide)
    (placed : (layout.append fields apart distinct).Places
        (gathered Stmt.touched ((implementation app).setup (κ := .unit))
          (entered (implementation app).module.methods none)) := by derived decide +kernel)
    (pinned : (layout.append fields apart distinct).Honors
        (gathered Stmt.pins ((implementation app).setup (κ := .unit))
          (entered (implementation app).module.methods none)) := by derived decide +kernel)
    (conforms : Interface.Conform (implementation app).module.interfaces
        (implementation app).module.methods :=
      by implements_proof)
    (uniform : UniformBodies ((implementation app).setup (κ := .unit))
        (implementation app).module.methods none :=
      by uniform_proof)
    (ownership : Ownership ((implementation app).setup (κ := .unit))
        (entered (implementation app).module.methods none) :=
      by ownership_proof) : Contract :=
  (implementation app).deployed name
    (layout := .use (layout.append fields apart distinct) placed pinned)
    (conforms := conforms) (uniform := uniform) (ownership := ownership)

/-- A layout keeps every root of an earlier one as it was: the same data
in the same region from the same slot. -/
abbrev Preserves (prior next : Layout) : Prop :=
  ∀ p ∈ prior.placed, p ∈ next.placed

/-- What a default proof reports about the first root that a revision does
not keep. -/
@[explains Preserves] def Preserves.problem (prior next : Layout) : String :=
  match prior.placed.find? (· ∉ next.placed) with
  | some p =>
    let sameName (q : Placed) := q.decl.name == p.decl.name && q.decl.region == p.decl.region
    match next.placed.find? sameName with
    | some q =>
      if q.decl = p.decl then
        s!"The revision moves the storage root `{p.decl.name}` from slot \
          {Layout.slotName p.base} to slot {Layout.slotName q.base}. The proxy's storage stays \
          where it is, so a revision keeps every root at its slot."
      else
        s!"The revision changes the data that the storage root `{p.decl.name}` holds. The \
          proxy's storage stays as it is, so a revision keeps every root's type. Add a root \
          for the new data."
    | none =>
      s!"The revision's layout drops the storage root `{p.decl.name}`. Keep every root of \
        the implementation it replaces in the layout, so that no new root takes its slot."
  | none => ""

/-- A proposed implementation that preserves existing roots, including
their types, regions and exact slots. It may add roots anywhere disjoint.
The owner must verify that the deployed candidate matches this source. -/
structure Revision (prior : Contract) where
  contract : Contract
  preserves : Preserves prior.layout contract.layout := by derived decide +kernel

end UUPS
end Omegyu.Std
