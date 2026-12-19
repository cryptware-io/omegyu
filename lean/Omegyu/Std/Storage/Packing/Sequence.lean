import Omegyu.Std.Storage.Packing.Nested
import Omegyu.Std.Storage.Packing.Focus

/-!
# Storage sequences

Keep the logical length in the ordinary count cell. The data region of
a packed sequence uses one word per group of elements. Reading a Lean
list from a state applies the same element decoder as an indexed load.
Addressable elements retain their individual locations.
-/

namespace Omegyu

/-- A list of independently addressable elements. Retain the child
projection once so nested accesses need no further instance search. -/
structure Listing (σ : Shape) (S : (Ty → Type) → Type) (V : Ty → Type)
    extends Ref V (.list σ) where
  child : Ref V σ → S V

end Omegyu

namespace Omegyu.Std.Packing

variable {t : Ty} {V : Ty → Type} {ι : Operand}

/-- A list or array with a compact data area. -/
structure Sequence (V : Ty → Type) (_lane : Lane.Total t) where
  base : Ref V (.list (.value .u256))

/-- Each element has its own complete image, possibly several words
or a mixture of packed words and dynamic heads. -/
structure Cells (V : Ty → Type) (f : Schema t) where
  base : Ref V (.list f.access.storage)

/-- A reference to one element. -/
structure Element (V : Ty → Type) (_lane : Lane.Total t) where
  word : Ref V (.value .u256)
  index : Expr V .u256

variable {lane : Lane.Total t}

def Element.load (s : Element V lane) : Code V ι (Expr V t) := do
  val (lane.extract s.index (← s.word.load))

def Element.set (s : Element V lane) (x : Expr V t) : Code V ι Unit := do
  let x ← val x
  s.word.set (lane.replace s.index (← s.word.load) x)

def Sequence.item (s : Sequence V lane) (i : Expr V .u256) : Element V lane :=
  ⟨s.base.item (lane.index i), i⟩

/-- Reuse the sequence's count, bounds checks and index arithmetic.
Only the handle returned to the caller changes. -/
structure Rows (V : Ty → Type) (l : Lane.Total t) (S : (Ty → Type) → Type) where
  data : Sequence V l
  bind : Focus V t → S V

def Element.focus (p : Element V lane) : Focus V t :=
  .lane lane p.index p.word

/-- Both Lean collection types get the same physical layout, decoder
and executable places. -/
structure Entries (α : Type) where
  shape : Shape
  Handle : (Ty → Type) → Type
  read : List shape.denote → List α
  store : {V : Ty → Type} → Ref V (.list shape) → Handle V
  info : StorageInfo (.list shape)

namespace Entries

def direct (α : Type) {σ S} [Storable α σ S] : Entries α :=
  ⟨σ, Listing σ S, List.map Storable.ofShape, fun r => ⟨r, Storable.store α⟩,
    .list (StorageInfo.of α)⟩

def packed {α : Type} (l : Lane.Total t) (decode : t.denote → α) : Entries α :=
  ⟨.value .u256, fun W => Sequence W l, fun ws => (l.decode ws).map decode,
    fun r => ⟨r⟩, .packedList t l.width⟩

def cells {α : Type} (f : Schema t) (decode : t.denote → α) : Entries α :=
  ⟨f.access.storage, fun V => Cells V f, List.map (decode ∘ f.access.decode),
    fun r => ⟨r⟩, .list f.access.info⟩

def rows {α S} (b : Binding α S) (l : Lane.Total b.ty) : Entries α :=
  ⟨.value .u256, fun V => Rows V l S, fun ws => (l.decode ws).map b.decode,
    fun r => ⟨⟨r⟩, b.bind⟩, .packedList b.ty l.width⟩

def of (α : Type) {σ S} [Storable α σ S] : Entries α :=
  match Storable.inlineValue (α := α) with
  | none =>
    match Storable.members (α := α) with
    | none => direct α
    | some b =>
      if h : Lane.Shareable (layout b.ty) then
        rows b ⟨Lane.of _ h, layout_total _⟩
      else direct α
  | some ⟨τ, decode⟩ =>
    let f := layout τ
    if h : Lane.Shareable f then packed ⟨Lane.of f h, layout_total τ⟩ decode
    else if σ.beq (.value τ) && σ.span ≤ f.storage.size && !improves τ then direct α
    else cells (representation τ) decode

@[instance_reducible] def list {α : Type} (e : Entries α) :
    Storable (List α) (.list e.shape) e.Handle :=
  ⟨{ ofShape := e.read, store := e.store, info := e.info }⟩

@[instance_reducible] def array {α : Type} (e : Entries α) :
    Storable (Array α) (.list e.shape) e.Handle :=
  ⟨{ ofShape := fun xs => (e.read xs).toArray, store := e.store, info := e.info }⟩

end Entries
end Omegyu.Std.Packing

namespace Omegyu.Storable

open Std.Packing

instance list {α : Type} [p : StoragePlan α] : StoragePlan (List α) :=
  p.bind fun {σ S} [Storable α σ S] => ⟨_, _, (Entries.of α).list⟩

instance array {α : Type} [p : StoragePlan α] : StoragePlan (Array α) :=
  p.bind fun {σ S} [Storable α σ S] => ⟨_, _, (Entries.of α).array⟩

end Omegyu.Storable
