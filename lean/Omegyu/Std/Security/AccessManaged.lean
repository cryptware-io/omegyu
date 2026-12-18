import Omegyu.Dsl.Deriving.Interface
import Omegyu.Std.Security.Initializable
import Omegyu.Std.Security.Lock

/-!
# Managed access

`AccessManaged.manage M` protects every mutable method of M with the
selector of that method, leaves its views public, and installs the
IAccessManaged routes. Pass an explicit `Writes M` to choose between
restricted and public writes within one interface. Use
`AccessManaged.managed M` in an initialization plan.

The authority must implement the two-result AccessManager protocol.
The transient flag is observable by the manager during consumption only.
A failed call rolls it back with the rest of the frame.
-/

namespace Omegyu.Std

open Dsl

structure IAccessManaged where
  authority : View Address
  setAuthority (newAuthority : Address) : Call Unit
  isConsumingScheduledOp : View Bytes4
  deriving Interface

/-- Only the two methods invoked by managed targets. -/
structure IAccessManager where
  canCall (caller target : Address) (selector : Bytes4) : View (Bool × U32)
  consumeScheduledOp (caller : Address) (data : Bytes) : Call Unit
  deriving Interface

namespace AccessManaged

inductive Event where
  | AuthorityUpdated (authority : Address)
  deriving Events

inductive Error where
  | AccessManagedUnauthorized (caller : Address)
  | AccessManagedInvalidAuthority (authority : Address)
  deriving Errors

def manager : Root (.value .address) := { name := "Omegyu.Std.AccessManaged.authority" }
def consuming : Root (.value .bool) :=
  { name := "Omegyu.Std.AccessManaged.consuming", region := .transient }

def magic : BitVec 32 :=
  let sig := IAccessManaged.isConsumingScheduledOp.sig
  (selector sig.name sig.params).setWidth 32

@[evm_simp] private def update : Action [Address] Unit := fun next => do
  let live ← hasCode next
  require next != 0 && live else Error.revert (.AccessManagedInvalidAuthority next)
  manager.ref ≔ next
  Event.emit (.AuthorityUpdated next)

/-- Reject an empty initial authority as well as an invalid replacement. -/
def init : Action [Address] Unit := fun next => Code.block (update next)

def authority : IAccessManaged.authority.Handler := manager.ref.load

def setAuthority : IAccessManaged.setAuthority.Handler := fun next => do
  let current ← manager.ref.load
  require caller != 0 && caller == current else Error.revert (.AccessManagedUnauthorized caller)
  update next

def isConsumingScheduledOp : IAccessManaged.isConsumingScheduledOp.Handler := do
  let held ← consuming.ref.load
  if held then return .const magic else return .const 0#32

def Internal.check (id : BitVec 32) {V : Ty → Type} : Code V Unit := do
  let current ← Code.block authority
  let target := IAccessManager.Handle.mk current
  let answer ← target.canCall caller self (.const id)
  if !answer.fst then
    require 0 < answer.snd else Error.revert (.AccessManagedUnauthorized caller)
    Lock.holding consuming do
      target.consumeScheduledOp caller (← msgData)

/-- The two cells have disjoint permissions, enforced on every installed
entry and on the constructor. -/
inductive Setup : Permission where
  | start (a : Expr Ty.denote .address) : Setup (update a).toUnit

inductive Management : Permission where
  | first (body : Stmt Ty.denote .unit) :
    Stmt.Protected manager.decl Setup body → Management (Initializable.start body).toUnit
  | read : Management (authority (V := Ty.denote)).toStmt
  | rotate (a : Expr Ty.denote .address) : Management (setAuthority a).toUnit

inductive Schedule : Permission where
  | probe : Schedule (isConsumingScheduledOp (V := Ty.denote)).toStmt
  | consume (id : BitVec 32) : Schedule (Internal.check id (V := Ty.denote)).toUnit

def authorityClaim : Reservation :=
  { root := manager.decl, entry := Stmt.Protected manager.decl Management, initial := Setup }

def flagClaim : Reservation :=
  { root := consuming.decl, entry := Stmt.Protected consuming.decl Schedule }

def administration : Module :=
  { methods :=
      [{ IAccessManaged.authority.sig.implement authority with claims := [authorityClaim, flagClaim] },
       IAccessManaged.setAuthority.sig.implement setAuthority,
       IAccessManaged.isConsumingScheduledOp.sig.implement isConsumingScheduledOp]
    interfaces := [IAccessManaged.interface] }

def Internal.policy (id : BitVec 32) : Policy where
  write := ⟨fun body => .bind (Internal.check id).toUnit fun _ => body⟩

def protect (m : Method) : Method := m.around (Internal.policy (m.selector.setWidth 32))

/-- The exact write signatures, including payable entry points. -/
def writesOf (app : Module) : List Sig :=
  (app.methods.filter (·.mutability != .view)).map Method.sig

/-- Explicit choices are exhaustive and disjoint. They refer to the
installed typed signatures. The order of these lists is immaterial. -/
structure Writes (app : Module) where
  restricted : List Sig
  publicWrites : List Sig := []
  covers : ∀ sig ∈ writesOf app, sig ∈ restricted ∨ sig ∈ publicWrites := by decide +kernel
  installed : ∀ sig ∈ restricted ++ publicWrites, sig ∈ writesOf app := by decide +kernel
  separate : ∀ sig ∈ restricted, sig ∉ publicWrites := by decide +kernel

/-- With no explicit policy, even future writes are protected. -/
def Writes.all (app : Module) : Writes app where
  restricted := writesOf app
  covers _ h := .inl h
  installed := by simp
  separate := by simp

/-- Public writes use the original handler. All other methods use the
existing policy, which leaves view calls unchanged. -/
def Writes.apply {app : Module} (choices : Writes app) (m : Method) : Method :=
  if m.sig ∈ choices.publicWrites then m else protect m

def manage (m : Module) (writes : Writes m := .all m) : Module :=
  administration ++ {m with methods := m.methods.map writes.apply}

/-- Install the guarded application and validate the initial authority together. -/
def managed (m : Module) (writes : Writes m := .all m) : Initializable.Part [Address] where
  cell := manager.ref
  api := manage m writes
  setup := init

end AccessManaged
end Omegyu.Std
