import Omegyu.Dsl.Arguments
import Omegyu.Dsl.Deriving.Interface
import Omegyu.Dsl.Parts
import Omegyu.Std.Security.Capability
import Omegyu.Std.ERC.ERC1967Proxy

/-! # Atomic initialization and versioned migration

Every proxy runs the code of one implementation, so a call sets that
code up where a constructor would. `part.proxied "Name"` deploys a part,
or several composed with `++`, as such an implementation. The part's
constructor becomes the nonpayable `initialize` method, which the proxy's
constructor calls once. An implementation with runtime code can never
accept that call.

Shared code holds no value of its own. A part whose constructor returns
one keeps it in storage first, `part.kept "name"`, where only setup
writes it and each method that reads it loads it once.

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
  valid : 0 < prior ∧ prior < next := by
    derived first
      | decide
      | refuse "A migration starts from an initialized version and moves to a later one. Give \
          versions with `0 < prior` and `prior < next`."

variable {V : Ty → Type} {ι κ : Operand} {params : List Operand}

def step (prior next : U64) (body : Stmt V ι .unit) : Code V ι Unit := do
  require (← version.ref.load) == .const (prior.setWidth 256) else Error.revert .InvalidInitialization
  version.ref ≔ .const busy
  body
  version.ref ≔ .const (next.setWidth 256)
  Event.emit (.Initialized (.const next))

def start (body : Stmt V ι .unit) : Code V ι Unit := do
  require !(← hasCode self) else Error.revert .InvalidInitialization
  step 0 1 body

def migrate (m : Migration) (authority : Authority) (body : Stmt V ι .unit) : Code V ι Unit := do
  authority.authorize
  step m.prior m.next body

/-- Initializers close over a statement, which cannot replace their
continuation. Neither that statement nor ordinary methods may write
the version word or delegate. -/
inductive Access : Permission where
  | later {ι : Operand} (m : Migration) (auth : Authority) (body : Stmt Ty.denote ι .unit) :
      Stmt.Private version.decl (auth.check (ι := ι) (V := Ty.denote)).toUnit →
      Stmt.Private version.decl body → Access (migrate m auth body).toUnit
  | first {ι : Operand} (body : Stmt Ty.denote ι .unit) : Stmt.Private version.decl body →
      Access (start body).toUnit

def claim : Reservation := { root := version.decl, entry := Stmt.Protected version.decl Access }

/-- A fixed implementation cannot delegate or overwrite the proxy slot. -/
def fixed : Reservation :=
  let root := ERC1967Proxy.Slots.Roots.implementation.decl
  { root, entry := Stmt.Private root }

def layout : Layout :=
  ERC1967Proxy.Slots.layout.append (Layout.For.namespaced [version.decl]).layout

/-! ## A value kept in storage -/

/-- Where code behind a proxy keeps a value of `ι` under a name. -/
def root (ι : Operand) (name : String) : Root (.value ι.ty) := { name }

/-- All code may read a kept value. Only setup writes it, including when
another component uses the same root. -/
inductive Kept (store : Root (.value ι.ty)) : Permission where
  | use {κ : Operand} {τ : Ty} (k : ι.ty.denote → Stmt Ty.denote κ τ) :
    (∀ v, Stmt.Protected store.decl (Kept store) (k v)) →
      Kept store (.bind (.load store.ref) k)
  | first {κ : Operand} (body : Stmt Ty.denote κ .unit) : Kept store (start body).toUnit

end Omegyu.Std.Initializable

namespace Omegyu

variable {ι κ : Operand} {params : List Operand}

/-- The method with the value its contract installed kept in storage. It
loads the value once, on entry, and every read uses that. A method that
reads no installed value is the same code and loads nothing. -/
def Method.kept (store : Root (.value ι.ty)) (m : Method ι) : Method κ :=
  m.rewrite
    (fun _ st =>
      if Stmt.gather Stmt.imageReads (Fn.blank m.body) = [] then st.given (.load store.ref)
      else .bind (.load store.ref) fun v => st.given (.ret (.var v)))
    fun _ _ _ quiet => by
      split
      · exact quiet.given (.load _)
      · exact .bind (.load _) fun _ => quiet.given (.ret _)

/-- No storage root that the part's code touches has the name of a kept
value, so keeping the value overwrites nothing of the part's. -/
abbrev Part.Separate (p : Part params ι) (name : String) : Prop :=
  ∀ r ∈ gathered Stmt.touched (p.setup (κ := .unit)) (entered p.module.methods none),
    r.Distinct (Std.Initializable.root ι name).decl

/-- Decide that the name of a kept value is no storage root of its part. -/
macro "separate_proof" : tactic =>
  `(tactic| derived first
    | decide +kernel
    | refuse "A storage root of this part already has the name of the kept value, which \
        would overwrite it. Keep the value under a name of its own.")

/-- The part with its value in storage, for code behind a proxy: every
proxy runs the same code, which holds no value of its own. The constructor
stores what it returned under `name`. A method that reads the value loads
it once, on entry. The storage is reserved, so only setup writes it. -/
def Part.kept (p : Part params ι) (name : String)
    (_fixed : ι.ty.dynamic = false := by fixed_proof)
    (_fresh : name ≠ Std.Initializable.version.name := by
      derived first
        | decide
        | refuse "The kept value has the name of the storage root where initialization \
            records that it ran. Keep the value under another name.")
    (_separate : p.Separate name := by separate_proof) : Part params .unit where
  setup := Fn.map
    (fun body => .bind body fun v => .store (Std.Initializable.root ι name).ref (.var v)) p.setup
  module :=
    { methods := p.module.methods.map (Method.kept (Std.Initializable.root ι name))
      interfaces := p.module.interfaces }
  cells := ⟨(Std.Initializable.root ι name).ref⟩ :: p.cells
  claims :=
    { root := (Std.Initializable.root ι name).decl
      entry := Stmt.Protected (Std.Initializable.root ι name).decl
        (Std.Initializable.Kept (Std.Initializable.root ι name)) } :: p.claims

/-- The part, which installs nothing, as a part of the empty tuple. -/
def Part.plain (p : Part params ι) (stored : ι = .unit) : Part params .unit :=
  match ι, stored, p with
  | _, rfl, p => p

end Omegyu

namespace Omegyu.Std.Initializable

variable {V : Ty → Type} {κ : Operand} {params : List Operand}

/-! ## The initializer -/

/-- The signature of the method that sets a part up behind a proxy:
`initialize` with the arguments of the part's constructor. -/
def sig (params : List Operand) : Sig := { name := "initialize", params := params.map Operand.ty }

/-- A part's constructor as the code of its initializer: it runs once, on
an account without code, while the version word is busy. -/
def init (p : Part params .unit) : Fn V κ (params.map Operand.ty) .unit :=
  Fn.map (fun body => (start body).toUnit) p.setup

/-- The method that sets a part up behind a proxy. It carries the claims
on the version word, on the proxy's slot and on what the part reserves. -/
def entry (p : Part params .unit) : Method κ where
  name := "initialize"
  params := params.map Operand.ty
  body := init p
  claims := claim :: fixed :: p.claims

/-- A part as the code behind proxies: its initializer, then its methods. -/
def module (p : Part params .unit) : Module .unit :=
  { methods := [entry p], interfaces := [[sig params]] } ++ p.module

/-- A part as the contract behind proxies: nothing runs where the code is
deployed, and `initialize` sets each proxy up. -/
def hosted (p : Part params .unit) : Part [] .unit :=
  { (module p).behind with cells := p.cells }

end Omegyu.Std.Initializable

namespace Omegyu.Layout.For

/-- Reserve the implementation slot, then extend the layout with
the application's pinned and automatic roots. -/
def proxy {roots : List FieldDecl} {pins : List Placed}
    (e : Extension Std.ERC1967Proxy.Slots.layout roots pins :=
      by derived exact Omegyu.Layout.Extension.inferred _ _ _) : For roots pins :=
  .extend Std.ERC1967Proxy.Slots.layout e

end Omegyu.Layout.For

namespace Omegyu

open Lean Elab Tactic in
/-- Check that a part installs nothing before it runs behind proxies. A
part written for every contract installs nothing, which this determines. -/
elab "stored_proof" : tactic => Derived.guard (complete := false) do
  evalTactic (← `(tactic| first
    | rfl
    | refuse "This part's constructor returns a value for its code to hold, but every proxy \
        runs the same code. Keep the value in storage first: `part.kept \"<name>\"`."))

open Std.Initializable in
/-- Deploy a part, or several composed with `++`, as the code behind
proxies. Its constructor becomes the `initialize` method, which a proxy's
constructor calls once with the same arguments. A part that installs a
value keeps it in storage first, with `kept`. The layout reserves the
proxy's implementation slot. The other options are those of
`Part.deployed`. -/
def Part.proxied {ι : Operand} {params : List Operand} (p : Part params ι) (name : String)
    (stored : ι = .unit := by stored_proof)
    (receive : Option (Receiver .unit) := none)
    (declared : Declared := .inferred)
    (distinct : (hosted (p.plain stored)).cells.Pairwise Part.Cell.Distinct := by distinct_proof)
    (layout : Layout.For
        (gathered Stmt.touched ((hosted (p.plain stored)).setup (κ := .unit))
          (entered (hosted (p.plain stored)).module.methods receive))
        (gathered Stmt.pins ((hosted (p.plain stored)).setup (κ := .unit))
          (entered (hosted (p.plain stored)).module.methods receive)) :=
      by derived exact Omegyu.Layout.For.proxy)
    (emits : declared.Emits
      (gathered Stmt.emitted ((hosted (p.plain stored)).setup (κ := .unit))
        (entered (hosted (p.plain stored)).module.methods receive)) := by
      declared_proof)
    (raises : declared.Raises
      (gathered Stmt.raised ((hosted (p.plain stored)).setup (κ := .unit))
        (entered (hosted (p.plain stored)).module.methods receive)) := by
      declared_proof)
    (conforms : Interface.Conform (hosted (p.plain stored)).module.interfaces
        (hosted (p.plain stored)).module.methods := by
      implements_proof)
    (uniform : UniformBodies ((hosted (p.plain stored)).setup (κ := .unit))
        (hosted (p.plain stored)).module.methods receive := by
      uniform_proof)
    (ownership : Ownership ((hosted (p.plain stored)).setup (κ := .unit))
        (entered (hosted (p.plain stored)).module.methods receive) := by
      ownership_proof) :
    Contract :=
  (hosted (p.plain stored)).deployed name (receive := receive) (declared := declared)
    (distinct := distinct) (layout := layout) (emits := emits) (raises := raises)
    (conforms := conforms) (uniform := uniform) (ownership := ownership)

end Omegyu
