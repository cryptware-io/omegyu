import Omegyu.Dsl.Code
import Omegyu.Std.Storage.Packing.Indexed

/-!
# Storage schemas for copied values

A schema is a finite expression of raw leaves, checked formats, products
and sequences. Each sequence uses the same choice of stride, including
sequences nested inside other elements. Its head remains one word.
-/

namespace Omegyu.Std.Packing

/-- The input of a product can be recovered from the selected components.
This extra law is unnecessary for a one-way field projection. -/
inductive Schema : Ty → Type 1 where
  | raw (t : Ty) : Schema t
  | pack (f : Format a) (inner : Schema f.storage) : Schema a
  | pair (src : Image a b) (whole : ∀ x, src.join (src.fst x) (src.snd x) = x)
      (left : Schema a) (right : Schema b) : Schema src.ty
  | array (inner : Schema a) : Schema (.array a)
  | packed (lane : Lane a) : Schema (.array a)

variable {a : Ty} {ts : List Ty}

@[reducible] def Schema.access : {a : Ty} → Schema a → Access a
  | _, .raw t => .raw t
  | _, .pack f r => .pack f r.access
  | _, .pair src _ l r => .pair src l.access r.access
  | _, .array r => (Indexed.whole r.access).array
  | _, .packed l => (Indexed.shared l).array

/-- Preserve raw subtrees when the conversion would be an identity. -/
inductive Change (t : Ty) : Type 1 where
  | same
  | via (r : Schema t) (width : r.access.storage.span = t.size)

namespace Change

def use : Change a → Schema a
  | .same => .raw a
  | .via r _ => r

theorem use_size (s : Change a) : s.use.access.storage.span = a.size := by
  cases s with
  | same => rfl
  | via _ width => exact width

def cons (head : Change a) (tail : Change (.tuple ts)) : Change (.tuple (a :: ts)) :=
  match head, tail with
  | .same, .same => .same
  | h, r =>
    .via (.pair (.cons a ts) (fun _ => rfl) h.use r.use)
      ((congrArg (· + r.use.access.storage.span) h.use_size).trans
        (congrArg (a.size + ·) r.use_size))

def finish (f : Format a) : Change f.side → Schema a
  | .same => .pack f (.raw f.storage)
  | .via r _ =>
    if h : f.storage = f.side then .pack f (h.symm ▸ r)
    else .pack f (.pair f.image (Image.whole _ _) (.raw f.block.ty) r)

theorem finish_size (f : Format a) (s : Change f.side) :
    (finish f s).access.storage.span = f.storage.size := by
  cases s with
  | same => rfl
  | via r width =>
    simp only [finish]
    split
    · next h =>
      have span : ∀ {x y : Ty} (e : x = y) (z : Schema x), z.access.storage.span = x.size →
          (e ▸ z : Schema y).access.storage.span = y.size := by
        intro x y e z h
        subst y
        exact h
      exact span h.symm r width
    · exact (congrArg (f.block.ty.size + ·) width).trans f.image.size.symm

/-- Checked elements must still be converted when their size is unchanged. -/
def elements (f : Format a) (side : Change f.side) : Change (.array a) :=
  if h : Lane.Shareable f then .via (.packed (Lane.of f h)) rfl
  else .via (.array (finish f side)) rfl

def beneficial (f : Format a) (side : Change f.side) : Bool :=
  match side with
  | .same => f.storage.size < a.size
  | .via .. => true

def array (f : Format a) (side : Change f.side) : Change (.array a) :=
  if decide (Lane.Shareable f) || beneficial f side then elements f side else .same

def vector (f : Format a) (s : Change f.side) :
    (n : Nat) → Change (.tuple (Vector.fields f n).sides)
  | 0 => .same
  | n + 1 => cons s (vector f s n)

def transport {a b : Ty} (h : a = b) (s : Change a) : Change b := h ▸ s

def sum (fs : Fields ts) (s : Change (.tuple fs.sides)) (names : List String) (label : String) :
    Change (fs.sum names label).side :=
  if h : ts ≠ [] then
    if size : tagWidth ts.length < 257 then
      transport (by rw [Fields.sum, dite_eq_left h, dite_eq_left size]; rfl) s
    else .same
  else .same

mutual

def ofType : (t : Ty) → Change (layout t).side
  | .array t => array (layout t) (ofType t)
  | .tuple ts _ => ofFields ts
  | .sum ts ns l => sum (layouts ts) (ofFields ts) ns l
  | .vector t n pos =>
    if small : n ≤ 2 ^ 256 then
      transport (by rw [layout, dite_eq_left small]; rfl) (vector (layout t) (ofType t) n)
    else .same
  | .uint _ | .int _ | .fixed _ | .bool | .address | .wide _ | .bytes | .string => .same

def ofFields : (ts : List Ty) → Change (.tuple (layouts ts).sides)
  | [] => .same
  | t :: ts => cons (ofType t) (ofFields ts)

end

end Change

def representation (t : Ty) : Schema t := Change.finish (layout t) (Change.ofType t)

def improves (t : Ty) : Bool := Change.beneficial (layout t) (Change.ofType t)

namespace Change

variable {ts : List Ty} {a : Ty}

def Total (c : Change a) : Prop := ∀ x, c.use.access.Fits x

private theorem same_total (a : Ty) : (Change.same (t := a)).Total :=
  fun _ => trivial

private theorem cons_total {l : Change a} {r : Change (.tuple ts)}
    (hl : l.Total) (hr : r.Total) : (cons l r).Total := by
  cases l <;> cases r
  · exact same_total _
  all_goals exact fun x => ⟨hl x.1, hr x.2⟩

theorem finish_total (f : Format a) (ok : ∀ x, f.Fits x)
    {c : Change f.side} (hc : c.Total) : ∀ x, (finish f c).access.Fits x := by
  cases c with
  | same => exact fun x => ⟨ok x, trivial⟩
  | via r width =>
    simp only [finish]
    split
    · next h =>
      have cast : ∀ {x y : Ty} (e : x = y) (z : Schema x), (∀ v, z.access.Fits v) →
          ∀ v, (e ▸ z : Schema y).access.Fits v := by
        intro x y e z valid
        subst y
        exact valid
      exact fun x => ⟨ok x, cast h.symm r hc _⟩
    · exact fun x => ⟨ok x, trivial, hc _⟩

private theorem array_total (f : Format a) (ok : ∀ x, f.Fits x)
    {c : Change f.side} (hc : c.Total) : (array f c).Total := by
  unfold array
  split
  · unfold elements
    split
    · exact fun _ x _ => ok x
    · exact fun _ x _ => finish_total f ok hc x
  · exact same_total _

private theorem vector_total (f : Format a) {c : Change f.side} (hc : c.Total) (n : Nat) :
    (vector f c n).Total := by
  induction n with
  | zero => exact same_total _
  | succ _ ih => exact cons_total hc ih

private theorem transport_total {a b : Ty} {c : Change a} (h : a = b) (ok : c.Total) :
    (transport h c).Total := by
  subst b
  exact ok

private theorem sum_total (fs : Fields ts) {s : Change (.tuple fs.sides)} (hs : s.Total)
    (ns : List String) (l : String) : (sum fs s ns l).Total := by
  unfold sum
  split
  · split
    · exact transport_total _ hs
    · exact same_total _
  · exact same_total _

mutual
theorem ofType_total : (t : Ty) → (ofType t).Total
  | .array t => array_total (layout t) (layout_total t) (ofType_total t)
  | .tuple ts _ => ofFields_total ts
  | .sum ts ns l => sum_total (layouts ts) (ofFields_total ts) ns l
  | .vector t n pos => by
    rw [ofType]
    split
    · exact transport_total _ (vector_total (layout t) (ofType_total t) n)
    · exact same_total _
  | .uint _ | .int _ | .fixed _ | .bool | .address | .wide _ | .bytes | .string =>
    same_total _

theorem ofFields_total : (ts : List Ty) → (ofFields ts).Total
  | [] => same_total _
  | t :: ts => cons_total (ofType_total t) (ofFields_total ts)
end

end Change

/-- The default schema adds no range condition on any payload. Bounds
on sizes are separate. Only an explicit narrowing can reject a field. -/
theorem representation_total (t : Ty) (x : t.denote) : (representation t).access.Fits x :=
  Change.finish_total (layout t) (layout_total t) (Change.ofType_total t) x

/-- A whole value can be replaced using any public input. A schema
that narrows a recursive edge must check the input before installation
and cannot serve as an unrestricted value instance. -/
structure Whole (t : Ty) where
  schema : Schema t
  total : ∀ x, schema.access.Fits x

def Whole.packed (t : Ty) : Whole t := ⟨representation t, representation_total t⟩

/-- Keep the native codec on a tie unless a nested collection
needs conversion. Expose primitive references to the simplifier.
`stored_schema` proves that the same criterion covers those cases. -/
@[reducible] def stored : (t : Ty) → Whole t
  | .uint ⟨_ + 1, _⟩ | .int ⟨_ + 1, _⟩ | .fixed ⟨_ + 1, _⟩
  | .bool | .address | .wide _ | .bytes | .string => ⟨.raw _, fun _ => trivial⟩
  | t => if improves t then .packed t else ⟨.raw t, fun _ => trivial⟩

/-- Clear every head of a removed item. A dynamic sequence owns its
count and its data is inaccessible once that count is zero. -/
def Schema.clear {V : Ty → Type} {ι : Operand} :
    {t : Ty} → (s : Schema t) → Ref V s.access.storage → Code V ι Unit
  | _, .raw t, p => p.set (.const t.zero)
  | _, .pack _ r, p => r.clear p
  | _, .pair _ _ l r, p => do
    l.clear p.fst
    r.clear p.snd
  | _, .array _, p => p.count.set (.const 0)
  | _, .packed _, p => p.count.set (.const 0)

/-- One completely owned value. Its physical shape can contain
nested collections, even when the public type is a sum. -/
abbrev Cell (V : Ty → Type) (f : Schema a) := Ref V f.access.storage

variable {V : Ty → Type} {ι : Operand} {f : Schema a}

def Cell.load (s : Cell V f) : Code V ι (Expr V a) := f.access.read s

def Cell.set (s : Cell V f) (x : Expr V a) : Code V ι Unit := f.access.write s x

/-- A mapped or standalone value determines both its schema and its read
type. Keep only the source operand in the handle, so inference still works
when the storage instance is a projection from a generic layout. -/
@[instance_reducible] def StoredCell (V : Ty → Type) (result : Operand) :=
  Cell V (stored result.ty).schema

def StoredCell.load {result : Operand} (p : StoredCell V result) {E : (Ty → Type) → Type}
    [name : result.Named E] : Code V ι (E V) :=
  name.named (Code V ι) (Cell.load (f := (stored result.ty).schema) p)

/-- Use the same reader in a standalone cell and when the parent
embeds this value in a larger block. -/
def Whole.data {t : Ty} {α : Type} (f : Whole t) (decode : t.denote → α) :
    StorageData α f.schema.access.storage (fun V => Cell V f.schema) where
  ofShape := decode ∘ f.schema.access.decode
  store := fun r => r
  info := f.schema.access.info
  inlineValue := some ⟨t, decode⟩

/-- Optional evidence that the public type can be passed as one
value. A missing instance leaves the alternative handles available. -/
class Cell.Replacement (α : Type) where
  value : Option ((t : Ty) × Value α t)

instance {α : Type} {t : Ty} [v : Value α t] : Cell.Replacement α := ⟨some ⟨t, v⟩⟩
instance (priority := low) {α : Type} : Cell.Replacement α := ⟨none⟩

/-- Consult this evidence only after all component plans succeed. -/
@[instance_reducible] def Cell.choose {α : Type} {σ S} [r : Replacement α]
    (movable : Bool) (separate : StorageData α σ S) : StoragePlan α :=
  match movable, r.value with
  | true, some ⟨t, v⟩ => .accept ((Whole.packed t).data v.ofVal)
  | _, _ => .accept separate

end Omegyu.Std.Packing

namespace Omegyu

open Std.Packing in
/-- A copied value uses its storage schema wherever the reference occurs.
Explicit storage instances still supply their own writable handles. -/
instance (priority := low) Storable.value {α : Type} {t : Ty} [Value α t] {E} [AsExpr α t E] :
    Storable α (stored t).schema.access.storage
      (fun V => StoredCell V α) :=
  ⟨(stored t).data (ofVal (α := α))⟩

/-- Keep the wire type of a value and use its compact representation in storage. -/
def Compact (α : Type) := α

open Std.Packing in
instance {α : Type} {τ : Ty} [Value α τ] {E} [AsExpr α τ E] :
    Storable (Compact α) (representation τ).access.storage
      (fun V => ReadAs V α (Cell V (representation τ)) Cell.load) :=
  ⟨(Whole.packed τ).data (ofVal (α := α))⟩

end Omegyu
