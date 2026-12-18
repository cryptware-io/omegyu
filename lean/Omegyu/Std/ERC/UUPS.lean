import Omegyu.Lang.Call
import Omegyu.Std.ERC.ERC1967Proxy
import Omegyu.Std.Security.Initializable

/-!
# UUPS implementations with an application-selected upgrade check

`UUPS.custom` accepts an initializer plan and a check on the proposed
implementation. It installs no ownership methods of its own.

`UUPS.owned "Name" methods layout` installs two-step ownership and the
UUPS v5 upgrade interface. The initial owner is accepted only during
proxy construction. The implementation records its own address in code.
Use `UUPS.onlyOwner` for application-specific privileged actions.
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

def identify : Action [] Address := pure self

def onlyOwner : Action [] Unit := Code.block (Ownable.onlyOwner roles.ownership)

def onlyProxy : Action [] Unit := do
  let here ← immutable Address
  let installed ← ERC1967Proxy.Slots.store.implementation.load
  require self != here && installed == here else Error.revert .UUPSUnauthorizedCallContext

def init : IInitializeOwner.«initialize».Handler := fun owner => do
  onlyProxy
  Code.block (Initializable.start (Ownable.init roles.ownership owner).toUnit)

def transition (m : Initializable.Migration) {V} (body : Stmt V .unit) : Code V Unit := do
  onlyProxy
  Code.block (Initializable.migrate m (.owner roles.ownership) body)

/-- The active proxy's current owner may run this transition once. -/
def migrate (m : Initializable.Migration) {V} (action : Code V Unit) : Code V Unit :=
  transition m action.toUnit

def proxiableUUID : IERC1822Proxiable.proxiableUUID.Handler := do
  let here ← immutable Address
  require self == here else Error.revert .UUPSUnauthorizedCallContext
  return .const uuid

def byOwner : Action [Address] Unit := fun _ => Ownable.onlyOwner roles.ownership

def upgrade (authorizeUpgrade : Action [Address] Unit) :
    IUUPS.upgradeToAndCall.Handler := fun target data => do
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
  | evolve (m : Initializable.Migration) (body : Stmt Ty.denote .unit) :
    Stmt.Private Initializable.version.decl body →
    Stmt.Private ERC1967Proxy.Slots.Roots.implementation.decl body →
    Stmt.Private Roles.Roots.ownership.decl body →
    Access (transition m body).toUnit
  | guard : Access (Ownable.onlyOwner roles.ownership (V := Ty.denote)).toUnit
  | owner : Access (roles (V := Ty.denote)).ownership.owner.load.toStmt
  | pending : Access (roles (V := Ty.denote)).ownership.pendingOwner.load.toStmt
  | nominate (a : Expr Ty.denote .address) :
    Access (Ownable.transferOwnership roles.ownership a).toUnit
  | accept : Access (Ownable.acceptOwnership (V := Ty.denote) roles.ownership).toUnit
  | renounce : Access (Ownable.renounceOwnership (V := Ty.denote) roles.ownership).toUnit

def reserve (root : FieldDecl) : Reservation :=
  { root, entry := Stmt.Protected root Access }

def claims : List Reservation :=
  [reserve ERC1967Proxy.Slots.Roots.implementation.decl, reserve Roles.Roots.ownership.decl,
    reserve Initializable.version.decl]

def upgrades (authorizeUpgrade : Action [Address] Unit) : Module :=
  { methods := [
      IERC1822Proxiable.proxiableUUID.sig.implement proxiableUUID,
      IUUPS.UPGRADE_INTERFACE_VERSION.sig.implement (pure (text "5.0.0")),
      IUUPS.upgradeToAndCall.sig.implement (upgrade authorizeUpgrade)]
    interfaces := [IERC1822Proxiable.interface, IUUPS.interface] }

def module : Module :=
  { methods := [{ IInitializeOwner.«initialize».sig.implement init with claims }]
    interfaces := [IInitializeOwner.interface] } ++
    upgrades byOwner ++ Ownable.module roles.ownership

def request (admin : Address) : Request :=
  let sig := IInitializeOwner.«initialize».sig
  .method sig (Values.encode sig.params (admin, ()))

def initializer (admin : Address) : ByteArray := (request admin).data

def owned (name : String) (app : Module) (fields : Layout := .empty)
    (apart : ∀ a ∈ layout.placed, ∀ b ∈ fields.placed, a.Apart b := by decide +kernel)
    (distinct : ∀ a ∈ layout.placed, ∀ b ∈ fields.placed, a.Distinct b := by decide)
    (placed : ∀ r ∈ gathered Stmt.touched (Sig.Out.fn .address identify)
        (entered (module ++ app).methods none),
      r ∈ (layout.append fields apart distinct).decls := by decide +kernel)
    (pinned : ∀ p ∈ gathered Stmt.pins (Sig.Out.fn .address identify)
        (entered (module ++ app).methods none),
      (layout.append fields apart distinct).base? p.decl = some p.base := by decide +kernel)
    (conforms : Interface.Conform (module ++ app).interfaces (module ++ app).methods :=
      by implements_proof)
    (bound : BoundResults (Sig.Out.fn .address identify) (module ++ app).methods none :=
      by decide +kernel)
    (uniform : UniformBodies (Sig.Out.fn .address identify) (module ++ app).methods none :=
      by uniform_proof)
    (ownership : Ownership (Sig.Out.fn .address identify) (entered (module ++ app).methods none) :=
      by ownership_proof) : Contract :=
  (module ++ app).deployed name identify
    (layout := .use (layout.append fields apart distinct) placed pinned)
    (conforms := conforms) (bound := bound) (uniform := uniform) (ownership := ownership)

/-- A proposed implementation that preserves existing roots, including
their types, regions and exact slots. It may add roots anywhere disjoint.
The owner must verify that the deployed candidate matches this source. -/
structure Revision (prior : Contract) where
  contract : Contract
  preserves : ∀ p ∈ prior.layout.placed, p ∈ contract.layout.placed := by decide +kernel

end UUPS
end Omegyu.Std
