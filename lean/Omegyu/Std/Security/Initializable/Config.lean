import Omegyu.Std.Security.Initializable
import Omegyu.Std.Security.Restricted
import Omegyu.Lang.Policy

/-! # Per-instance configuration for shared implementations

Run the original constructor during setup. Store its validated result
in one dedicated namespace, including every word of a record. A handler
that uses this value takes one snapshot at entry. Other handlers need
no additional storage reads.
-/

namespace Omegyu.Std.Initializable

open Dsl

structure Config (C : Contract) where
  name : String
  fresh : name ≠ version.name := by decide
  separate : ∀ r ∈ C.layout.decls, r.region ≠ .persistent ∨ r.name ≠ name := by decide +kernel
  noReceiver : C.receive = none := by rfl
  nonpayable : C.ctorPayable = false := by rfl

namespace Config

variable {C : Contract} (cfg : Config C) {V : Ty → Type} {σ τ : Ty}

def root : Root (.value C.ctorResult) := { name := cfg.name }

def invoke : {ts : List Ty} → Fn V ts σ → Args V ts → Stmt V σ
  | [], f, _ => f
  | _ :: _, f, (x, xs) => .bind (.ret x) fun v => invoke (f v) xs

def setup (args : Args V C.ctorParams) : Code V Unit := do
  let value ← invoke C.ctor args
  cfg.root.ref ≔ value

def rewriteImage (read : (t : Ty) → Stmt V t) : {t : Ty} → Stmt V t → Stmt V t
  | _, .bind x k => .bind (rewriteImage read x) fun v => rewriteImage read (k v)
  | _, .ite b yes no => .ite b (rewriteImage read yes) (rewriteImage read no)
  | _, .loop n seed body => .loop n seed fun i v => rewriteImage read (body i v)
  | _, .immutable t => read t
  | _, st => st

def snapshot (v : V σ) (t : Ty) : Stmt V t :=
  if eq : σ = t then .ret (.var (eq ▸ v)) else .immutable t

private theorem quiet (value : σ.denote) (st : Stmt Ty.denote τ) (h : st.ReadOnly) :
    (rewriteImage (snapshot (σ := σ) value) st).ReadOnly := by
  induction h <;> simp only [rewriteImage]
  case immutable => unfold snapshot; split <;> constructor
  all_goals constructor <;> assumption

def withConfig : Wrap :=
  ⟨fun st => .bind (.load cfg.root.ref) fun v => rewriteImage (snapshot v) st⟩

def policy : Policy where
  view := cfg.withConfig
  write := cfg.withConfig
  quiet st h := .bind (.load _) fun v => quiet v st h

def route (m : Method) : Method :=
  m.around (if Stmt.gather Stmt.requested (Fn.blank m.body) = [] then .none else cfg.policy)

/-- Ordinary code may read the configuration. Writes require the
constructor-only gate, including when another component uses this root. -/
inductive Access (cfg : Config C) : Permission where
  | use {τ : Ty} (k : C.ctorResult.denote → Stmt Ty.denote τ) :
    (∀ v, Stmt.Protected cfg.root.decl (Access cfg) (k v)) →
      Access cfg (.bind (.load cfg.root.ref) k)
  | first (body : Stmt Ty.denote .unit) : Access cfg (start body).toUnit

def part {init runtime} (_ : Restricted C runtime init) : Part C.ctorParams where
  cell := cfg.root.ref
  api := { methods := C.methods.map cfg.route, interfaces := C.interfaces }
  reservations := [{ root := cfg.root.decl, entry := Stmt.Protected cfg.root.decl cfg.Access }]
  setup := Handler.ofArgs cfg.setup

variable {init runtime} (limit : Restricted C runtime init)

def plan : Plan C.ctorParams := { parts := [cfg.part limit] }

/-- Account for every entry and for creation of the shared implementation.
The original restriction on destinations is interpreted at the snapshot
taken by each call. Setup uses the original constructor's own surface. -/
structure Installed (target : Contract) : Prop where
  entries : target.entries = (cfg.plan limit).entry :: C.methods.map cfg.route
  noReceiver : target.receive = none
  localInit : ∀ c, Fn.All (Stmt.Limited c {}) target.ctor

def Installed.install {cfg : Config C} {limit : Restricted C runtime init} {target : Contract}
    (_ : cfg.Installed limit target) : Contract := target

end Config
end Omegyu.Std.Initializable
