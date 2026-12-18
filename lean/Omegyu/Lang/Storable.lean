import Omegyu.Lang.Value
import Omegyu.Lang.Binding

/-!
# Lean types in storage

`Storable α σ S` says that a structure of storage of shape `σ` holds a
Lean value of type `α`, and that code holds a place of it as an `S V`.
Instance search finds `σ` and `S` from `α`. The default instance in
`Std/Storage/Packing/Nested.lean` chooses the physical layout of a whole value.
A function `κ → β` gives a mapping, a pair gives a two-field record,
and a structure or inductive uses the fields and alternatives derived
in `Omegyu/Dsl/Deriving.lean`. The instances compose at any depth.

What code holds of a place is typed by the Lean type: `Store V α`.  For a
value it is the place itself, with `load` and `≔`; for a mapping `m[k]` is
the store of the value at a key; for a list `at` and `grow` give the store
of an element; for a structure each field is a function of the same name.
A handle can also select one part of a shared word. Lists and arrays
select their handles in `Omegyu/Std/Storage/Packing/Sequence.lean`.

`s.as α p` is what a state holds at a place, as a Lean value of type `α`:
`State.view` read through the instances.
-/

/-- `f` with the value at `k` replaced by `x`: what a write at a key of a
mapping does to the function it holds. -/
def Function.update {κ β : Type} [DecidableEq κ] (f : κ → β) (k : κ) (x : β) : κ → β :=
  fun k' => if k' = k then x else f k'

namespace Omegyu

variable {V : Ty → Type}

/-- What storage that was never written holds: zeros, no elements, and in a
sum the first alternative. -/
def Shape.blank : (σ : Shape) → σ.denote
  | .gap _ => ()
  | .value τ => τ.zero
  | .map _ rest => fun _ => rest.blank
  | .prod a b => (a.blank, b.blank)
  | .list _ => []
  | .sum [] => none
  | .sum (a :: _) => some (.inl a.blank)

/-- Adapting a copied field requires recovery of every public input.
The two physical handles must also be recoverable from the public
handle. A stored image may have more than one encoding. -/
structure CopyView (α β : Type) (S T : (Ty → Type) → Type) where
  ty : Ty
  save : ty.denote → α
  read : α → ty.denote
  recover : ∀ x, read (save x) = x
  decode : ty.denote → β
  bind : {V : Ty → Type} → S V → T V
  parts : {V : Ty → Type} → T V → S V
  inverse : ∀ {V : Ty → Type} (s : S V), parts (bind s) = s

/-- A record can expose a mixture of inline members and independent
storage heads. Interpreting this tree must reproduce the same handle.
A record constructor has to preserve every exposed component. -/
inductive Components : Type → ((Ty → Type) → Type) → Type 1 where
  | inline {α S} (view : Binding α S) : Components α S
  | root {α S} (shape : Shape) (info : StorageInfo shape)
      (read : shape.denote → α) (store : ∀ {V}, Ref V shape → S V) : Components α S
  | product {α β S T} (left : Components α S) (right : Components β T) :
      Components (α × β) (fun V => S V × T V)
  | assemble {α β S} (make : α → β) (fields : β → α)
      (inverse : ∀ x, fields (make x) = x) (body : Components α S) : Components β S
  | copied {α β S T} (view : CopyView α β S T) (body : Components α S) : Components β T
  | field {α S} (name : String) (body : Components α S) : Components α S

def Components.binding {α S} : Components α S → Option (Binding α S)
  | .inline b => some b
  | .field _ body => body.binding
  | _ => none

/-- A structure of shape `σ` holds a Lean value of type `α`, and code holds
a place of it as an `S V`. -/
structure StorageData (α : Type) (σ : Shape) (S : (Ty → Type) → Type) where
  /-- The Lean value of what the structure holds. -/
  ofShape : σ.denote → α
  /-- The place as code holds it. -/
  store : {V : Ty → Type} → Ref V σ → S V
  info : StorageInfo σ := .raw
  /-- A replaceable value can share words with adjacent fields when a
  generic record is instantiated. Addressable subtrees keep their handles. -/
  inlineValue : Option ((τ : Ty) × (τ.denote → α)) := none
  /-- Only a decomposable record can share its boundaries. -/
  components : Option (Components α S) := none
  /-- Whether an enclosing sum may discard this payload on replacement.
  Independent roots retain their contents even while inactive. -/
  replaceable : Bool := inlineValue.isSome

/-- A rejected specialization has no handle, decoder or reference. -/
class StorageSelection (α : Type) (σ : outParam Shape)
    (handle : outParam (Option ((Ty → Type) → Type))) where
  data : match handle with
    | none => PUnit.{2}
    | some S => StorageData α σ S

/-- A resolved storage instance. Only success can supply this evidence,
including when a type is nested under a collection. -/
abbrev Storable (α : Type) (σ : outParam Shape) (S : outParam ((Ty → Type) → Type)) :=
  StorageSelection α σ (some S)

/-- Pass a single dictionary per child through generic applications.
Keep the shape as a projection from that dictionary, so exposing the
handle does not expand the entire layout. -/
class StoragePlan (α : Type) where
  shape : Shape
  handle : Option ((Ty → Type) → Type)
  selection : StorageSelection α shape handle

-- When indexing an open field, the instance index sees reducible
-- declarations. Expose the shape without inspecting the child plan.
attribute [reducible] StoragePlan.shape

namespace StoragePlan

variable {α β : Type}

@[instance_reducible] def reject : StoragePlan α := ⟨.gap 0, none, ⟨⟨⟩⟩⟩

@[instance_reducible] def accept {σ S} (d : StorageData α σ S) : StoragePlan α :=
  ⟨σ, some S, ⟨d⟩⟩

/-- The continuation receives a checked handle and its corresponding
data. The selection stays a projection from the original plan. -/
@[instance_reducible] def bind (p : StoragePlan α)
    (f : ∀ {σ S}, [Storable α σ S] → StoragePlan β) : StoragePlan β :=
  match p.handle, p.selection with
  | none, _ => reject
  | some S, i => @f p.shape S i

/-- An independent outer shape is known even while its child plan
is open. A mapping, for example, always has a separate base. -/
abbrev lift (p : StoragePlan α) (shape : Shape)
    (f : ∀ {S}, [Storable α p.shape S] → (T : (Ty → Type) → Type) × Storable β shape T) :
    StoragePlan β :=
  let result : (t : Option ((Ty → Type) → Type)) × StorageSelection β shape t :=
    match p.handle, p.selection with
    | none, _ => ⟨none, ⟨⟨⟩⟩⟩
    | some S, i => let ⟨T, j⟩ := @f S i; ⟨some T, j⟩
  ⟨shape, result.1, result.2⟩

instance (priority := low) resolved {σ S} [i : Storable α σ S] : StoragePlan α :=
  ⟨σ, some S, i⟩

instance select [p : StoragePlan α] : StorageSelection α p.shape p.handle := p.selection

end StoragePlan

namespace Storable

abbrev ofShape {α : Type} {σ S} [i : Storable α σ S] : σ.denote → α := i.data.ofShape

abbrev store (α : Type) {σ S} [i : Storable α σ S] {V : Ty → Type} :
    Ref V σ → S V := i.data.store

abbrev info (α : Type) {σ S} [i : Storable α σ S] : StorageInfo σ := i.data.info

abbrev inlineValue {α : Type} {σ S} [i : Storable α σ S] :
    Option ((τ : Ty) × (τ.denote → α)) := i.data.inlineValue

abbrev replaceable (α : Type) {σ S} [i : Storable α σ S] : Bool :=
  i.data.replaceable

def components (α : Type) {σ S} [i : Storable α σ S] : Components α S :=
  i.data.components.getD (.root σ i.data.info i.data.ofShape i.data.store)

abbrev members {α : Type} {σ S} [i : Storable α σ S] : Option (Binding α S) :=
  (components α).binding

end Storable

/-- Descriptive information for the very instance that selects the shape. -/
def StorageInfo.of (α : Type) {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S] :
    StorageInfo σ := Storable.info α

/-- The shape of the structure that holds an `α`. -/
abbrev Shape.of (α : Type) {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S] : Shape := σ

/-- A place of storage holding a value of `α`, as code holds it. -/
abbrev Store (V : Ty → Type) (α : Type) {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S] :
    Type :=
  S V

/-- A storage location that can be used by any handler. Pass one to a
module to choose its location once for all of its methods. -/
abbrev StoreOf (α : Type) {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S] :=
  {V : Ty → Type} → Store V α

/-- A mapping from the keys `κ` stands for to structures holding `β`. -/
def Mapping (_κ _β : Type) (τ : Ty) (σ : Shape) (S : (Ty → Type) → Type)
    (_at : ∀ {W : Ty → Type}, Ref W σ → S W) (V : Ty → Type) : Type :=
  Ref V (.map τ σ)

namespace Storable

/-- A function is a mapping: the value at a key is what the function gives
for the Lean value the key's words stand for. -/
@[reducible] instance map {κ β : Type} {τ : Ty} [Value κ τ] [p : StoragePlan β] :
    StoragePlan (κ → β) :=
  p.lift (.map τ p.shape) fun {S} [i : Storable β p.shape S] =>
    ⟨Mapping κ β τ p.shape S (fun r => i.data.store r),
      ⟨{ info := .mapping (StorageInfo.of β)
         ofShape := fun f k => ofShape (f (toVal k))
         store := fun r => r }⟩⟩

end Storable

/-- The place of a structure as code holds it, for the type it holds. -/
def Ref.as (α : Type) {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S] (r : Ref V σ) : S V :=
  Storable.store α r

/-- What a state holds at a place, as a Lean value of type `α`. -/
def State.as (s : State) (α : Type) {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S]
    (p : Place σ) : α :=
  Storable.ofShape (s.view p)

/-- A place of storage named by an index: `m[k]` for a mapping. -/
class Keyed (M : Type) (K : outParam Type) (R : outParam Type) where
  get : M → K → R

namespace Keyed

instance ref {κ : Ty} {rest : Shape} : Keyed (Ref V (.map κ rest)) (Expr V κ) (Ref V rest) :=
  ⟨Ref.get⟩

instance mapping {κ β : Type} {τ : Ty} {σ : Shape} {S : (Ty → Type) → Type}
    {select : ∀ {W : Ty → Type}, Ref W σ → S W} :
    Keyed (Mapping κ β τ σ S select V) (Expr V τ) (S V) :=
  ⟨fun m k => select (Ref.get m k)⟩

end Keyed

/-- A type whose whole value a contract keeps at a root of its own, named
after the type. -/
class Named (α : Type) where
  name : String

/-- An explicit identity survives renaming the Lean type. It also lets
two instances of the same component own different namespaces. -/
def Root.named (α : Type) {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S]
    (id : String) (region : Region := .persistent) : Root σ :=
  { name := id, region, info := StorageInfo.of α }

def Store.named {α : Type} {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S]
    (id : String) (region : Region := .persistent) : StoreOf α :=
  Storable.store α (Root.named α id region).ref

/-- The root holding a whole value of `α` in a region. -/
def Root.of (α : Type) {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S] [Named α]
    (region : Region := .persistent) : Root σ :=
  Root.named α (Named.name α) region

/-- The store of the root holding a whole value of `α` in a region. -/
def Store.root (α : Type) {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S] [Named α]
    (region : Region := .persistent) : StoreOf α :=
  Storable.store α (Root.of α region).ref

/-- What a state holds at the root of `α` in a region, as a Lean value. -/
def State.root (s : State) (α : Type) {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S]
    [Named α] (region : Region := .persistent) : α :=
  s.as α (Root.of α region).place

end Omegyu
