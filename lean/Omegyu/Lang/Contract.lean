import Omegyu.Lang.Effect
import Omegyu.Lang.Events
import Omegyu.Lang.Inventory
import Omegyu.Lang.Layout
import Omegyu.Lang.Index
import Omegyu.Lang.Ownership

/-!
# Contracts and their parts

A method is a Lean function from the variables of its parameters to a
statement, written once for every type of variables, so the same definition
is what proofs evaluate and what the compiler translates.

A module is a part of a contract: the methods it answers, over storage it
is given, and the interfaces it was built to implement.  Modules are
values, so a reusable part is a Lean definition, an abstract one is a Lean
function of what it leaves open, such as the place of its state, and a
contract is the modules appended, with its constructor and the roots its
code uses laid out.
-/

namespace Omegyu

namespace Fn

/-- The statement a function is at given arguments. -/
def apply : {params : List Ty} → Fn Ty.denote params result → Values params →
    Stmt Ty.denote result
  | [], f, _ => f
  | _ :: _, f, (x, xs) => apply (f x) xs

/-- The function with its statement changed, under the same parameters. -/
def map {V : Ty → Type} {result result' : Ty} (f : Stmt V result → Stmt V result') :
    {params : List Ty} → Fn V params result → Fn V params result'
  | [], body => f body
  | _ :: _, body => fun x => map f (body x)

theorem apply_map {result result' : Ty}
    (f : Stmt Ty.denote result → Stmt Ty.denote result') :
    {params : List Ty} → (body : Fn Ty.denote params result) → (args : Values params) →
      apply (map f body) args = f (apply body args)
  | [], _, _ => rfl
  | _ :: _, body, (x, xs) => apply_map f (body x) xs

/-- A property of the function's statement at all arguments. -/
def All {result : Ty} (P : Stmt Ty.denote result → Prop) :
    {params : List Ty} → Fn Ty.denote params result → Prop
  | [], body => P body
  | _ :: _, body => ∀ x, All P (body x)

theorem All.apply {result : Ty} {P : Stmt Ty.denote result → Prop} :
    {params : List Ty} → {body : Fn Ty.denote params result} → All P body →
      (args : Values params) → P (Fn.apply body args)
  | [], _, holds, _ => holds
  | _ :: _, _, holds, (x, xs) => All.apply (holds x) xs

theorem All.map {result result' : Ty} {P : Stmt Ty.denote result → Prop}
    {Q : Stmt Ty.denote result' → Prop} {f : Stmt Ty.denote result → Stmt Ty.denote result'}
    (step : ∀ st, P st → Q (f st)) :
    {params : List Ty} → {body : Fn Ty.denote params result} → All P body →
      All Q (Fn.map f body)
  | [], _, holds => step _ holds
  | _ :: _, _, holds => fun x => All.map step (holds x)

/-- A function's statement at variables that carry nothing. -/
def blank {result : Ty} : {params : List Ty} → Fn Blank params result → Stmt Blank result
  | [], f => f
  | _ :: _, f => blank (f ())

end Fn

/-- Proves that a method is not a view, or that a view's body is read-only
by following its statements. -/
macro "view_proof" : tactic =>
  `(tactic| first
    | (intro h; cases h; done)
    | (intro _; simp only [Fn.All]; repeat' (first | intro _ | constructor)))

/-- A method of a contract's interface.  A view carries the proof that its
body is read-only, so a method that writes cannot be declared one.  `names`
names the parameters in the ABI's JSON. -/
structure Method where
  name : String
  params : List Ty
  result : Ty := .unit
  mutability : Mutability := .nonpayable
  body : {V : Ty → Type} → Fn V params result
  reads : mutability = .view → Fn.All Stmt.ReadOnly (body (V := Ty.denote)) := by view_proof
  names : List String := []
  claims : List Reservation := []

namespace Method

/-- Whether a call may carry ether. -/
def payable (m : Method) : Bool := m.mutability = .payable

def selector (m : Method) : U256 := Omegyu.selector m.name m.params

/-- What a call of the method with the given arguments does. -/
def call (m : Method) (args : Values m.params) (c : Context) (s : State) :
    Result m.result.denote :=
  (Fn.apply m.body args).indexed.run c s

/-- The method as its callers name it. -/
def sig (m : Method) : Sig :=
  { name := m.name, params := m.params, result := m.result, mutability := m.mutability,
    names := m.names }

end Method

/-- A method's body is the same code at every two types of variables. -/
def Method.Uniform (m : Method) : Prop := Fn.Uniform m.body

/-- A list of methods whose bodies are uniform: one conjunct each, so that
a proof follows the list. -/
def Method.AllUniform : List Method → Prop
  | [] => True
  | m :: ms => m.Uniform ∧ Method.AllUniform ms

theorem Method.AllUniform.mem : {ms : List Method} → Method.AllUniform ms → ∀ m ∈ ms, m.Uniform
  | _ :: _, ⟨head, _⟩, _, .head _ => head
  | _ :: _, ⟨_, rest⟩, m, .tail _ mem => AllUniform.mem rest m mem

namespace Sig

/-- Whether a call through the signature reaches the method: the same name
and parameter types, which is what a selector hashes. -/
def reaches (sig : Sig) (m : Method) : Bool := m.name = sig.name ∧ m.params = sig.params

/-- A call through the signature reaches, as a contract routes it, a method
with exactly that signature: the result and mutability its caller expects. -/
def AnsweredBy (sig : Sig) (methods : List Method) : Prop :=
  (methods.find? sig.reaches).map Method.sig = some sig

/-- A call through the signature reaches no method, or one with exactly
that signature: methods put before others do not answer it otherwise. -/
def RespectedBy (sig : Sig) (methods : List Method) : Prop :=
  ∀ m ∈ methods.find? sig.reaches, m.sig = sig

instance (sig : Sig) (methods : List Method) : Decidable (sig.AnsweredBy methods) :=
  inferInstanceAs (Decidable (_ = _))

instance (sig : Sig) (methods : List Method) : Decidable (sig.RespectedBy methods) :=
  match h : methods.find? sig.reaches with
  | none => isTrue fun m mem => by rw [h] at mem; cases mem
  | some m =>
    if same : m.sig = sig then isTrue fun m' mem => by rw [h] at mem; cases mem; exact same
    else isFalse fun all => same (all m (by rw [h]; exact rfl))

end Sig

namespace Interface

/-- Some methods implement the interface: each of its signatures is
answered by its own.  It is a conjunction, one signature each, so that a
proof by `implements_proof` that fails names the signature. -/
def ImplementedBy : Interface → List Method → Prop
  | [], _ => True
  | sig :: sigs, methods => sig.AnsweredBy methods ∧ ImplementedBy sigs methods

/-- No method put before others answers a signature of the interface with
another signature. -/
def RespectedBy (I : Interface) (methods : List Method) : Prop :=
  ∀ sig ∈ I, sig.RespectedBy methods

/-- Some methods implement each of some interfaces. -/
def Conform : List Interface → List Method → Prop
  | [], _ => True
  | I :: Is, methods => I.ImplementedBy methods ∧ Conform Is methods

instance decImplementedBy :
    (I : Interface) → (methods : List Method) → Decidable (I.ImplementedBy methods)
  | [], _ => isTrue trivial
  | sig :: sigs, methods =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (sig.AnsweredBy methods)))
      (decImplementedBy sigs methods)

instance (I : Interface) (methods : List Method) : Decidable (I.RespectedBy methods) :=
  inferInstanceAs (Decidable (∀ _ ∈ I, _))

instance decConform :
    (Is : List Interface) → (methods : List Method) → Decidable (Conform Is methods)
  | [], _ => isTrue trivial
  | I :: Is, methods => @instDecidableAnd _ _ (decImplementedBy I methods) (decConform Is methods)

/-- A change of methods that keeps their signatures keeps what they
implement. -/
theorem ImplementedBy.map {f : Method → Method} (keeps : ∀ m, (f m).sig = m.sig) :
    {I : Interface} → {methods : List Method} → I.ImplementedBy methods →
      I.ImplementedBy (methods.map f)
  | [], _, _ => trivial
  | sig :: _, methods, ⟨answered, rest⟩ => by
    refine ⟨?_, ImplementedBy.map keeps rest⟩
    have reach : sig.reaches ∘ f = sig.reaches := by
      funext m
      have same := keeps m
      simp only [Function.comp, Sig.reaches, show (f m).name = m.name from congrArg Sig.name same,
        show (f m).params = m.params from congrArg Sig.params same]
    unfold Sig.AnsweredBy at answered ⊢
    rw [List.find?_map, reach, Option.map_map, show Method.sig ∘ f = Method.sig from funext keeps]
    exact answered

theorem Conform.map {f : Method → Method} (keeps : ∀ m, (f m).sig = m.sig) :
    {Is : List Interface} → {methods : List Method} → Conform Is methods →
      Conform Is (methods.map f)
  | [], _, _ => trivial
  | _ :: _, _, ⟨first, rest⟩ => ⟨first.map keeps, Conform.map keeps rest⟩

theorem Conform.append {methods : List Method} :
    {Is Js : List Interface} → Conform Is methods → Conform Js methods →
      Conform (Is ++ Js) methods
  | [], _, _, js => js
  | _ :: _, _, ⟨first, rest⟩, js => ⟨first, Conform.append rest js⟩

end Interface

/-- Reduce conformance as one decision so the kernel can share the
installed method list. On failure split the goal to name the offending
signature. The split also handles partially symbolic contracts. -/
macro "implements_proof" : tactic =>
  `(tactic| first
    | decide +kernel
    | (repeat' (first | exact True.intro | apply And.intro)
       all_goals first | exact of_decide_eq_true rfl | decide))

/-- A part of a contract: the methods it answers, and the interfaces it was
built to implement, which a contract made of it declares and must
implement.  Its storage is where its code puts it, laid out when the
contract is, so a part can be reused in any contract. -/
structure Module where
  methods : List Method := []
  interfaces : List Interface := []

/-- Two parts together, with the interfaces of both. -/
instance : Append Module where
  append a b := { methods := a.methods ++ b.methods, interfaces := a.interfaces ++ b.interfaces }

instance : EmptyCollection Module := ⟨{}⟩

/-- What a constructor and some methods name, each thing once: `leaf` says
it of a statement that contains no other. -/
def gathered {α : Type} [BEq α] (leaf : {τ : Ty} → Stmt Blank τ → List α)
    {ctorParams : List Ty} {result : Ty}
    (ctor : Fn Blank ctorParams result) (methods : List Method) : List α :=
  (Stmt.gather leaf (Fn.blank ctor)
    ++ methods.flatMap fun m => Stmt.gather leaf (Fn.blank m.body)).eraseDups

/-- What a contract does with ether sent to it alone, without the data of a
call: a payable method that has no name, parameters or result. -/
structure Receiver where
  body : {V : Ty → Type} → Stmt V .unit
  claims : List Reservation := []

/-- The receiver as a method, which the laws of methods then cover.  Its
name is not on the wire. -/
def Receiver.method (r : Receiver) : Method :=
  { name := "receive", params := [], mutability := .payable, body := r.body, claims := r.claims }

/-- Every way into a contract's code after deployment: its methods, then
its receiver if it has one. -/
def entered (methods : List Method) (receive : Option Receiver) : List Method :=
  methods ++ (receive.map (·.method)).toList

/-- All entry points have the same syntax at every choice of variables.
This includes the final handlers after composition and policy wrapping. -/
structure UniformBodies {ps : List Ty} {result : Ty} (init : {V : Ty → Type} → Fn V ps result)
    (entries : List Method) (receiver : Option Receiver) : Prop where
  ctor : Fn.Uniform init
  methods : Method.AllUniform entries
  receive : match receiver with
    | none => True
    | some r => Fn.Uniform (params := []) r.body

/-- Constructor results become available only after installation.
Every runtime entry, including the receiver, sees the same result type. -/
abbrev BoundResults {ps : List Ty} {result : Ty} (init : Fn Blank ps result)
    (entries : List Method) (receiver : Option Receiver) : Prop :=
  Stmt.gather Stmt.requested (Fn.blank init) = [] ∧
    (entered entries receiver).flatMap (fun m =>
      Stmt.gather Stmt.requested (Fn.blank m.body)) ⊆ [result]

/-- Ownership is checked before the inventory merges identical declarations.
The constructor receives no runtime permissions. -/
def Respects {ps : List Ty} {result : Ty} (init : Fn Ty.denote ps result)
    (entries : List Method) (owner : Reservation) : Prop :=
  Fn.All (Stmt.Protected owner.root owner.initial) init ∧
    Every (fun m : Method => Fn.All owner.entry m.body) entries

structure Ownership {ps : List Ty} {result : Ty} (init : Fn Ty.denote ps result)
    (entries : List Method) : Prop where
  unique : (entries.flatMap Method.claims).Pairwise Reservation.Compatible
  checked : Every (Respects init entries) (entries.flatMap Method.claims)

macro "ownership_proof" : tactic =>
  `(tactic| exact ⟨by first | decide +kernel | exact of_decide_eq_true rfl, by respect_storage⟩)

/-- A contract: what runs once when it is deployed, where its storage is
kept, the methods it answers and what it does with ether sent alone, which
it refuses without a receiver.  The uniformity proof ties these bodies to
what the inventory, evaluator and compiler each see.  It carries the proof that its layout places
every root its code reads or writes, so code cannot use storage the
contract has not laid out; when it pins its events and errors, the proof
that its code emits and raises only those; and the proof that it implements
the interfaces it declares, so a contract that declares one and lacks a
method of it, or answers one with another result or mutability, does not
elaborate. -/
structure Contract where
  name : String
  ctorParams : List Ty := []
  ctorPayable : Bool := false
  /-- The fixed-width value that the constructor embeds in the runtime. -/
  ctorResult : Ty := .unit
  fixed : ctorResult.dynamic = false := by decide +kernel
  ctor : {V : Ty → Type} → Fn V ctorParams ctorResult
  layout : Layout
  methods : List Method
  receive : Option Receiver := none
  bound : BoundResults ctor methods receive := by decide +kernel
  uniform : UniformBodies ctor methods receive := by uniform_proof
  ownership : Ownership ctor (entered methods receive) := by ownership_proof
  placed : ∀ root ∈ gathered Stmt.touched ctor (entered methods receive), root ∈ layout.decls := by
    decide +kernel
  /-- The events and errors the contract declares: by default those of its
  code. -/
  declared : Declared := .inferred
  emits : declared.Emits (gathered Stmt.emitted ctor (entered methods receive)) := by
    declared_proof
  raises : declared.Raises (gathered Stmt.raised ctor (entered methods receive)) := by
    declared_proof
  /-- The interfaces the contract declares it implements: those its modules
  were built to implement. -/
  interfaces : List Interface := []
  conforms : Interface.Conform interfaces methods := by implements_proof

namespace Contract

/-- Every way into the contract's code after deployment. -/
def entries (C : Contract) : List Method := entered C.methods C.receive

/-- What the constructor and the entries name, each thing once. -/
def gather {α : Type} [BEq α] (C : Contract) (leaf : {τ : Ty} → Stmt Blank τ → List α) : List α :=
  gathered leaf C.ctor C.entries

/-- The events the contract emits. -/
def events (C : Contract) : List EventDecl := C.gather Stmt.emitted

/-- The errors the contract reverts with. -/
def errors (C : Contract) : List ErrorDecl := C.gather Stmt.raised

/-- The methods the contract calls and any use of arbitrary calldata. -/
def calls (C : Contract) : List CallSite := C.gather Stmt.called

/-- The storage roots the contract's code reads or writes. -/
def roots (C : Contract) : List FieldDecl := C.gather Stmt.touched

/-- Whether the contract can send ether directly or through delegated code. -/
def pays (C : Contract) : Bool := !(C.gather Stmt.paid).isEmpty

end Contract
end Omegyu
