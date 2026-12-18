import Omegyu.Dsl.Arguments
import Omegyu.Dsl.Deriving.Interface
import Omegyu.Std.Security.Capability
import Omegyu.Std.ERC.ERC1967Proxy

/-! # Atomic initialization and versioned migration

A plan assembles methods and setup from the same ordered components.
Each component identifies its instance by a storage cell. The proxy
constructor calls one nonpayable initializer. An implementation with
runtime code can never accept that initializer.

One persistent word holds the completed version. During setup it holds
a value outside the version range, so no nested step can start.
-/

namespace Omegyu.Std.Initializable

open Dsl

inductive Error where
  | InvalidInitialization
  deriving Errors

inductive Event where
  | Initialized (version : U64)
  deriving Events

def version : Root (.value .u256) := { name := "Omegyu.Std.Initializable.version" }

def busy : U256 := 0x10000000000000000

structure Migration where
  prior : U64
  next : U64
  valid : 0 < prior ∧ prior < next := by decide

variable {V : Ty → Type} {ts us : List Ty}

def step (prior next : U64) (body : Stmt V .unit) : Code V Unit := do
  require (← version.ref.load) == .const (prior.setWidth 256) else Error.revert .InvalidInitialization
  version.ref ≔ .const busy
  body
  version.ref ≔ .const (next.setWidth 256)
  Event.emit (.Initialized (.const next))

def start (body : Stmt V .unit) : Code V Unit := do
  require !(← hasCode self) else Error.revert .InvalidInitialization
  step 0 1 body

def migrate (m : Migration) (authority : Authority) (body : Stmt V .unit) : Code V Unit := do
  authority.authorize
  step m.prior m.next body

/-- Initializers close over a statement, which cannot replace their
continuation. Neither that statement nor ordinary methods may write
the version word or delegate. -/
inductive Access : Permission where
  | later (m : Migration) (auth : Authority) (body : Stmt Ty.denote .unit) :
      Stmt.Private version.decl (auth.check (V := Ty.denote)).toUnit →
      Stmt.Private version.decl body → Access (migrate m auth body).toUnit
  | first (body : Stmt Ty.denote .unit) : Stmt.Private version.decl body →
      Access (start body).toUnit

def claim : Reservation := { root := version.decl, entry := Stmt.Protected version.decl Access }

structure Part (params : List Ty) where
  {τ : Ty}
  cell : Ref Ty.denote (.value τ)
  api : Module
  reservations : List Reservation := []
  setup : Sig.Action params .unit

@[evm_simp] def Part.invoke (part : Part ts) (args : Args V ts) : Code V Unit :=
  Curried.apply part.setup args

/-- Select a component's arguments from the initializer, in the same
curried notation as an ordinary handler. -/
def Part.on (part : Part ts)
    (project : {W : Ty → Type} → Curried W (Args.Input W ts) us) : Part us :=
  { part with setup := Handler.ofArgs fun args =>
      part.invoke (Args.collect (Curried.apply project args)) }

def Part.Distinct (a b : Part ts) : Prop :=
  a.cell.region ≠ b.cell.region ∨ a.cell.name ≠ b.cell.name ∨
    ∀ c path, a.cell.path.eval c = .ok path → b.cell.path.eval c ≠ .ok path

structure Plan (params : List Ty) where
  parts : List (Part params)
  distinct : parts.Pairwise Part.Distinct := by
    repeat' first | apply List.Pairwise.cons | exact List.Pairwise.nil
    all_goals simp [Omegyu.Std.Initializable.Part.Distinct]
    all_goals repeat' apply And.intro
    all_goals first
      | (left; exact of_decide_eq_true rfl)
      | (right; left; exact of_decide_eq_true rfl)

def run (args : Args V ts) : List (Part ts) → Code V Unit
  | [] => pure ()
  | part :: rest => do
    Code.block (part.invoke args)
    run args rest

def Plan.api (plan : Plan ts) : Module :=
  plan.parts.foldr (fun part rest => Part.api part ++ rest) (Module.ofMethods [])

def Plan.constructor (plan : Plan ts) : Sig.Action ts .unit :=
  Handler.ofArgs fun args => run args plan.parts

def Plan.sig (_ : Plan ts) : Sig := { name := "initialize", params := ts }

def Plan.init (plan : Plan ts) : plan.sig.Handler :=
  Handler.ofArgs fun args => start (run args plan.parts).toUnit

/-- A fixed implementation cannot delegate or overwrite the proxy slot. -/
def fixed : Reservation :=
  let root := ERC1967Proxy.Slots.Roots.implementation.decl
  { root, entry := Stmt.Private root }

def layout : Layout :=
  ERC1967Proxy.Slots.layout.append (Layout.For.namespaced [version.decl]).layout

def Plan.reservations (plan : Plan ts) := plan.parts.flatMap Part.reservations

def Plan.entry (plan : Plan ts) : Method :=
  { plan.sig.implement plan.init with claims := claim :: fixed :: plan.reservations }

def Plan.module (plan : Plan ts) : Module :=
  { methods := [plan.entry]
    interfaces := [[plan.sig]] } ++ plan.api

end Omegyu.Std.Initializable

namespace Omegyu.Layout.For

/-- Reserve the implementation slot, then extend the layout with
the application's pinned and automatic roots. -/
def proxy {roots : List FieldDecl} {pins : List Placed}
    (e : Extension Std.ERC1967Proxy.Slots.layout roots pins :=
      by exact Omegyu.Layout.Extension.inferred _ _ _) : For roots pins :=
  .extend Std.ERC1967Proxy.Slots.layout e

end Omegyu.Layout.For
