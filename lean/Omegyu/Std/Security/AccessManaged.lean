import Omegyu.Dsl.Deriving.Interface
import Omegyu.Std.Security.Initializable
import Omegyu.Std.Security.Lock

/-!
# Managed access

`AccessManaged.manage M` protects every mutable method of M with the
selector of that method, leaves its views public, and installs the
IAccessManaged routes. Pass an explicit `Writes M` to choose between
restricted and public writes within one interface.

`AccessManaged.managed part` is the part under a manager: its module is
managed, and its constructor takes the authority before its own
arguments. Deploy it directly or behind a proxy, alone or beside other
parts:

```
def limit : Part [Address] Unit :=
  AccessManaged.managed impl.module.behind { restricted := [ILimit.setLimit.sig] }
```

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
def init : Constructor [Address] Unit := fun next => Code.block (update next)

def authority : IAccessManaged.authority.Handler := manager.ref.load

def setAuthority : IAccessManaged.setAuthority.Handler := fun next => do
  let current ← manager.ref.load
  require caller != 0 && caller == current else Error.revert (.AccessManagedUnauthorized caller)
  update next

def isConsumingScheduledOp : IAccessManaged.isConsumingScheduledOp.Handler := do
  let held ← consuming.ref.load
  if held then return .const magic else return .const 0#32

def Internal.check (id : BitVec 32) {V : Ty → Type} {ι : Operand} : Code V ι Unit := do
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
  | start {ι : Operand} (a : Expr Ty.denote .address) : Setup (update (ι := ι) a).toUnit

inductive Management : Permission where
  | first {ι : Operand} (body : Stmt Ty.denote ι .unit) :
    Stmt.Protected manager.decl Setup body → Management (Initializable.start body).toUnit
  | read {ι : Operand} : Management (authority (ι := ι) (V := Ty.denote)).toStmt
  | rotate {ι : Operand} (a : Expr Ty.denote .address) :
    Management (setAuthority (ι := ι) a).toUnit

inductive Schedule : Permission where
  | probe {ι : Operand} :
    Schedule (isConsumingScheduledOp (ι := ι) (V := Ty.denote)).toStmt
  | consume {ι : Operand} (id : BitVec 32) :
    Schedule (Internal.check id (ι := ι) (V := Ty.denote)).toUnit

def authorityClaim : Reservation :=
  { root := manager.decl, entry := Stmt.Protected manager.decl Management, initial := Setup }

def flagClaim : Reservation :=
  { root := consuming.decl, entry := Stmt.Protected consuming.decl Schedule }

variable {ι : Operand}

def administration : Module ι :=
  { methods :=
      [{ IAccessManaged.authority.sig.implement authority with claims := [authorityClaim, flagClaim] },
       IAccessManaged.setAuthority.sig.implement setAuthority,
       IAccessManaged.isConsumingScheduledOp.sig.implement isConsumingScheduledOp]
    interfaces := [IAccessManaged.interface] }

def Internal.policy (id : BitVec 32) : Policy ι where
  write := ⟨fun body => .bind (Internal.check id).toUnit fun _ => body⟩

def protect (m : Method ι) : Method ι := m.around (Internal.policy (m.selector.setWidth 32))

/-- The exact write signatures, including payable entry points. -/
def writesOf (app : Module ι) : List Sig :=
  (app.methods.filter (·.mutability != .view)).map Method.sig

/-- Every method that changes state is in one of the two lists. -/
abbrev Writes.Covers (app : Module ι) (restricted publicWrites : List Sig) : Prop :=
  ∀ sig ∈ writesOf app, sig ∈ restricted ∨ sig ∈ publicWrites

/-- The lists name methods of the module that change state. -/
abbrev Writes.Installed (app : Module ι) (restricted publicWrites : List Sig) : Prop :=
  ∀ sig ∈ restricted ++ publicWrites, sig ∈ writesOf app

/-- No method is in both lists. -/
abbrev Writes.Separate (restricted publicWrites : List Sig) : Prop :=
  ∀ sig ∈ restricted, sig ∉ publicWrites

@[explains Writes.Covers]
def Writes.Covers.problem (app : Module ι) (restricted publicWrites : List Sig) : String :=
  match (writesOf app).find? fun sig => sig ∉ restricted ∧ sig ∉ publicWrites with
  | some sig =>
    s!"`{sig.name}` changes state, but it is in neither `restricted` nor `publicWrites`. List \
      every method that changes state in one of them, so that none stays open by accident."
  | none => ""

@[explains Writes.Installed]
def Writes.Installed.problem (app : Module ι) (restricted publicWrites : List Sig) : String :=
  match (restricted ++ publicWrites).find? (· ∉ writesOf app) with
  | some sig =>
    if app.methods.any (·.sig == sig) then
      s!"`{sig.name}` is a view, and views stay public. List only methods that change state."
    else
      s!"`{sig.name}` is listed, but this module has no method with that signature."
  | none => ""

@[explains Writes.Separate]
def Writes.Separate.problem (restricted publicWrites : List Sig) : String :=
  match restricted.find? (· ∈ publicWrites) with
  | some sig => s!"`{sig.name}` is in both `restricted` and `publicWrites`. List it in one."
  | none => ""

/-- Explicit choices are exhaustive and disjoint. They refer to the
installed typed signatures. The order of these lists is immaterial. -/
structure Writes (app : Module ι) where
  restricted : List Sig
  publicWrites : List Sig := []
  covers : Writes.Covers app restricted publicWrites := by derived decide +kernel
  installed : Writes.Installed app restricted publicWrites := by derived decide +kernel
  separate : Writes.Separate restricted publicWrites := by derived decide +kernel

/-- With no explicit policy, even future writes are protected. -/
def Writes.all (app : Module ι) : Writes app where
  restricted := writesOf app
  covers _ h := .inl h
  installed := by simp [Writes.Installed]
  separate := by simp [Writes.Separate]

/-- Public writes use the original handler. All other methods use the
existing policy, which leaves view calls unchanged. -/
def Writes.apply {app : Module ι} (choices : Writes app) (m : Method ι) : Method ι :=
  if m.sig ∈ choices.publicWrites then m else protect m

def manage (m : Module ι) (writes : Writes m := .all m) : Module ι :=
  administration ++ {m with methods := m.methods.map writes.apply}

/-- The part under a manager. Its module is managed. Its constructor takes
the authority first and validates it before the part's own constructor
runs. The authority's cell names the instance, so a contract has one
manager. -/
def managed {params : List Operand} (p : Part params ι)
    (writes : Writes p.module := .all p.module) : Part (Address :: params) ι where
  setup := fun authority =>
    Fn.map (fun body => .bind (init (.var authority)).toUnit fun _ => body) p.setup
  module := manage p.module writes
  cells := ⟨manager.ref⟩ :: p.cells
  claims := p.claims

end AccessManaged
end Omegyu.Std
