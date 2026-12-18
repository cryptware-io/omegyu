import Omegyu.Std.Storage.Packing.Mixed
import Omegyu.Std.Storage.Packing.Reservation

/-!
# Storage groups for parameterized records

A record may be instantiated with a value, a mapping or another mutable
record. Fold over its storage instances once the arguments are known.
A native field keeps a direct setter when it has no neighbors. The
enclosing record can still bind it to a shared block.
-/

namespace Omegyu.Std.Packing.Generic

/-- The offset, host read, reference and place must all follow one path
through a product. The indices let Lean use each projection directly. -/
inductive Route (σ : Shape) : (t : Shape) → Nat → (σ.denote → t.denote) →
    ((V : Ty → Type) → Ref V σ → Ref V t) → (Place σ → Place t) → Prop where
  | root : Route σ σ 0 id (fun _ => id) id
  | left {a b base read ref place} (parent : Route σ (.prod a b) base read ref place) :
      Route σ a base (fun w => (read w).1) (fun V r => (ref V r).fst) (fun p => (place p).fst)
  | right {a b base read ref place} (parent : Route σ (.prod a b) base read ref place) :
      Route σ b (base + a.span) (fun w => (read w).2)
        (fun V r => (ref V r).snd) (fun p => (place p).snd)

structure Location (σ t : Shape) where
  base : Nat
  read : σ.denote → t.denote
  ref : {V : Ty → Type} → Ref V σ → Ref V t
  place : Place σ → Place t
  route : Route σ t base read (@ref) place

namespace Location

variable {σ a b : Shape}

def root : Location σ σ := ⟨_, _, _, _, .root⟩

def left (p : Location σ (.prod a b)) : Location σ a :=
  ⟨_, _, _, _, .left p.route⟩

def right (p : Location σ (.prod a b)) : Location σ b :=
  ⟨_, _, _, _, .right p.route⟩

end Location

abbrev codec (α : Type) {s S} [Storable α s S] : Option ((t : Ty) × (t.denote → α)) :=
  match s with
  | .value _ | .prod .. => Storable.inlineValue (α := α)
  | _ => none

/-- For a non-replaceable field the original handle is known even before
the record layout reduces. In particular instance search can index maps. -/
abbrev select {α : Type} (direct shared : (Ty → Type) → Type) (codec : Option α) :
    (Ty → Type) → Type :=
  Option.casesOn codec direct fun _ => shared

/-- Expose both pieces of a replaceable value to the same traversal
as mutable records. Explicit slots continue to use the original root. -/
structure Embedded (α : Type) {s S} [Storable α s S] where
  Handle : (Ty → Type) → Type
  parts : Components α (select S Handle (codec α))

def embedded (α : Type) {s S} [Storable α s S] : Embedded α :=
  let original : Embedded α :=
    ⟨S, by cases codec α <;> exact Storable.components α⟩
  match h : codec α with
  | none => original
  | some ⟨t, decode⟩ =>
    if !Image.empty (layout t).side && firstWidth t != 0 then
      ⟨fun V => Mixed V t, by rw [h]; exact Mixed.components t decode⟩
    else original

def expands (α : Type) {s S} [Storable α s S] : Bool := (embedded α).parts.split

/-- A selected field. Its handle can be a mapping, a projection or any
other handle provided by the storage instance. -/
structure Field (σ : Shape) (α : Type) {s S} [Storable α s S] where
  offset : Nat
  Handle : (Ty → Type) → Type
  read : σ.denote → α
  store : {V : Ty → Type} → Ref V σ → select S Handle (codec α) V
  components : Components α (select S Handle (codec α))

abbrev Field.Result {σ α s S} [Storable α s S] (p : Field σ α) :=
  select S p.Handle (codec α)

def Field.members {σ α s S} [Storable α s S] (p : Field σ α) :
    Option (Binding α p.Result) := p.components.binding

/-- The projections in a record form a product indexed by its shape. -/
structure Record (P : Shape → Type 1) where
  shape : Shape
  info : StorageInfo shape
  fields : {σ : Shape} → Location σ shape → P σ

variable {P Q : Shape → Type 1}

def Record.get (r : Record P) : P r.shape := r.fields .root

def Record.map (r : Record P) (f : ∀ {σ}, P σ → Q σ) : Record Q :=
  ⟨r.shape, r.info, fun loc => f (r.fields loc)⟩

abbrev With (P : Shape → Type 1) (t : Shape) := fun σ => P σ × Location σ t

/-- Append a contiguous block, retaining the path to it. -/
abbrev Append (P : Shape → Type 1) :=
  (t : Shape) → StorageInfo t → Record (With P t)

def Record.append (r : Record P) : Append P := fun t info =>
  ⟨.prod r.shape t, .pair r.info info, fun loc =>
    (r.fields loc.left, loc.right)⟩

/-- The next block begins immediately after the completed fields. -/
structure Pending (P : Shape → Type 1) where
  append : Append P
  stop : Nat
  size : Nat
  ranges : List Bits
  names : List (String × Ty)
  share : (g : Group) → ranges.reverse <+: g.parts → StorageInfo (.value g.block.ty) →
    Record (With P (.value g.block.ty))

def empty (append : Append P) : Pending P :=
  ⟨append, 0, 0, [], [], fun g _ info => append (.value g.block.ty) info⟩

private def describe (g : Group) (names : List (String × Ty)) :
    StorageInfo (.value g.block.ty) :=
  match g with
  | ⟨1, parts, fits, apart⟩ =>
    if h : names.length = parts.length then
      .packed "" (Group.word ⟨1, parts, fits, apart⟩ rfl) names h
    else .raw
  | _ => .raw

def Pending.packed? (b : Pending P) (reserved := false) : Option (Record P) := do
  let n := slots b.stop
  let bs := b.ranges.reverse
  if !reserved && n > b.size then none
  else if h : (∀ a ∈ bs, a.offset + a.width ≤ n * 256) ∧ bs.Pairwise Bits.Apart then
    let g : Group := ⟨n, bs, h.1, h.2⟩
    let r := b.share g List.prefix_rfl (describe g b.names.reverse)
    return r.map Prod.fst
  else none

structure Builder (P : Shape → Type 1) where
  direct : Record P
  pending : Pending P
  dedicated : Bool

def Builder.finish (b : Builder P) : Record P :=
  if b.dedicated then b.direct else b.pending.packed?.getD b.direct

def start : Builder (fun _ => PUnit) :=
  ⟨⟨.gap 0, .raw, fun _ => ⟨⟩⟩, empty fun t info => ⟨t, info, fun loc => (⟨⟩, loc)⟩, true⟩

abbrev More (P : Shape → Type 1) (α : Type) {s S} [Storable α s S] := fun σ => Field σ α × P σ

/-- Appending a field preserves every earlier index. -/
private theorem earlier {xs ys : List Bits} {a : Bits} (h : (a :: xs).reverse <+: ys) :
    xs.reverse <+: ys := by
  rw [List.reverse_cons] at h
  exact (List.prefix_append _ _).trans h

/-- One checked prefix determines the new index and its range. -/
def part (g : Group) (t : Ty) (start : Nat) (xs : List Bits)
    (h : (⟨start, (layout t).stop start - start⟩ :: xs).reverse <+: g.parts)
    (side : Image.empty (layout t).side = true) : Part.Total g t where
  format := layout t
  index := ⟨xs.length, by simpa [Nat.lt_iff_add_one_le] using h.length_le⟩
  offset := start
  selected := by
    rw [List.reverse_cons] at h
    have before := h.getElem (i := xs.length) (by simp)
    rw [List.getElem_append_right (by simp)] at before
    simpa using before.symm
  empty := side
  total := layout_total t

private def Pending.add (b : Pending P) (α : Type) {s S} [Storable α s S]
    (name : String) (H : (Ty → Type) → Type) (k : Binding α (select S H (codec α)))
    (side : Image.empty (layout k.ty).side = true)
    (fallback : Append (More P α)) (offset : Nat) :
    Pending (More P α) where
  append := fallback
  stop := (layout k.ty).stop offset
  size := b.size + s.span
  ranges := ⟨offset, (layout k.ty).stop offset - offset⟩ :: b.ranges
  names := (name, k.ty) :: b.names
  share g prefix_ info :=
    let r := b.share g (earlier prefix_) info
    let p := part g k.ty offset b.ranges prefix_ side
    ⟨r.shape, r.info, fun loc =>
      let pair := r.fields loc
      ((⟨pair.2.base * 256 + p.offset, H, fun w => k.decode (p.read (pair.2.read w)),
        fun s => k.bind (.part p (pair.2.ref s)), .inline k⟩, pair.1), pair.2)⟩

/-- Classify the field once its instance is known. Only a binding
with an empty side component can share a block. -/
inductive Column (α : Type) {s S} [Storable α s S] where
  | separate (t : Shape) (info : StorageInfo t)
      (field : ∀ {σ}, Location σ t → Field σ α)
  | shared (H : (Ty → Type) → Type) (k : Binding α (select S H (codec α)))
      (side : Image.empty (layout k.ty).side = true)

variable {α : Type} {s S} [Storable α s S]

private def original {σ} (loc : Location σ s) : Field σ α :=
    ⟨loc.base * 256, S, fun w => Storable.ofShape (loc.read w), by
      intro V r
      cases codec α <;> exact Storable.store α (loc.ref r), by
      cases codec α <;> exact Storable.components α⟩

def Column.direct (α : Type) {s S} [Storable α s S] : Column α :=
  .separate s (StorageInfo.of α) original

def Column.of (α : Type) {s S} [Storable α s S] : Column α :=
  if (Storable.inlineValue (α := α)).isNone && (Storable.members (α := α)).isNone then
    direct α
  else
    match h : codec α with
    | none =>
      match Storable.members (α := α) with
      | none => direct α
      | some k =>
        let b : Binding α (select S S (codec α)) := by rw [h]; exact k
        if side : Image.empty (layout b.ty).side = true then .shared S b side else direct α
    | some ⟨t, decode⟩ =>
      let b : Binding α (select S (fun V => Focus V t) (codec α)) := by
        rw [h]; exact .leaf t decode
      if side : Image.empty (layout b.ty).side = true then .shared _ b side
      else if improves t then
        let schema := representation t
        .separate schema.access.storage schema.access.info fun loc =>
          ⟨loc.base * 256, fun V => Cell V schema,
            fun w => decode (schema.access.decode (loc.read w)), by
              intro V r
              rw [h]
              exact loc.ref r, by
              rw [h]
              exact .root schema.access.storage schema.access.info
                (decode ∘ schema.access.decode) (fun r => r)⟩
      else direct α

def Column.space : Column α → Reservation.Space
  | .separate t .. => .independent t.span
  | .shared _ k _ => .value k.ty

def Builder.seal (b : Builder P) : Pending P :=
  if b.pending.ranges.isEmpty then b.pending else empty b.finish.append

/-- The same typed append operation serves both an ordered cursor
and a position fixed relative to the parent. -/
def Column.attach (c : Column α) (group : Pending P) (name : String)
    (offset : Nat) : Builder (More P α) :=
  match c with
  | .separate t info field =>
    let r := (group.append t (.field name info)).map (Q := More P α)
      fun (xs, loc) => (field loc, xs)
    ⟨r, empty r.append, true⟩
  | .shared H k side =>
    let single := group.ranges.isEmpty && offset == 0
    if single && s.beq (.value k.ty) && (layout k.ty).storage.size ≥ s.span then
      let r := (group.append (.value k.ty) (.field name .raw)).map
        (Q := More P α) fun (xs, loc) =>
          (⟨loc.base * 256, H, fun w => k.decode (loc.read w),
            fun r => k.bind (.direct (loc.ref r)), .inline k⟩, xs)
      ⟨r, group.add α name H k side r.append offset, true⟩
    else
      let r := (group.append s (.field name (StorageInfo.of α))).map
        (Q := More P α) fun (xs, loc) => (original loc, xs)
      ⟨r, group.add α name H k side r.append offset,
        single && (Storable.members (α := α)).isSome &&
          s.span ≤ (layout k.ty).storage.size⟩

def Builder.atom (b : Builder P) (α : Type) {s S} [Storable α s S] (name : String) :
    Builder (More P α) :=
  let c := Column.of α
  match c with
  | .separate .. => c.attach b.seal name 0
  | .shared _ k _ =>
    Builder.casesOn b fun previous pending dedicated =>
      let bits := pending.stop % 256
      if bits = 0 || bits + firstWidth k.ty > 256 then
        c.attach (Builder.mk previous pending dedicated).seal name 0
      else c.attach pending name pending.stop

def Pending.map (b : Pending P) (f : ∀ {σ}, P σ → Q σ) : Pending Q :=
  let lift : ∀ {t σ}, With P t σ → With Q t σ := fun (xs, loc) => (f xs, loc)
  { b with
    append := fun t info => (b.append t info).map lift
    share := fun g prefix_ info => (b.share g prefix_ info).map lift }

/-- Interpret the same physical prefix through new projections. Pending
groups and completed blocks must both use the same reconstruction. -/
def Builder.map (b : Builder P) (f : ∀ {σ}, P σ → Q σ) : Builder Q :=
  ⟨b.direct.map f, b.pending.map f, b.dedicated⟩

/-- Once a field's handle has been chosen, changing its physical block
keeps both the handle type and its host value type. -/
structure View (σ : Shape) (α : Type) (S : (Ty → Type) → Type) where
  offset : Nat
  read : σ.denote → α
  store : {V : Ty → Type} → Ref V σ → S V

abbrev Extend (P : Shape → Type 1) (α : Type) (S : (Ty → Type) → Type) :=
  fun σ => View σ α S × P σ

def View.pair {σ α β S T} (l : View σ α S) (r : View σ β T) :
    View σ (α × β) (fun V => S V × T V) :=
  ⟨l.offset, fun w => (l.read w, r.read w), fun s => (l.store s, r.store s)⟩

def View.map {σ α β S} (v : View σ α S) (make : α → β) : View σ β S :=
  ⟨v.offset, make ∘ v.read, v.store⟩

def View.assoc {σ A B C} {X Y Z : (Ty → Type) → Type}
    (v : View σ ((A × B) × C) (fun V => (X V × Y V) × Z V)) :
    View σ (A × B × C) (fun V => X V × Y V × Z V) :=
  ⟨v.offset, fun w => ((v.read w).1.1, (v.read w).1.2, (v.read w).2),
    fun s => ((v.store s).1.1, (v.store s).1.2, (v.store s).2)⟩

/-- A record traversal needs only a way to place a column and a way
to reinterpret its projections. The same fold can therefore run before
the explicit positions are known or while building consecutive words. -/
structure Traversal (F : (Shape → Type 1) → Type u) where
  map : ∀ {P Q}, F P → (∀ {σ}, P σ → Q σ) → F Q
  atom : ∀ {P}, F P → (α : Type) → {s : Shape} → {S : (Ty → Type) → Type} →
    [Storable α s S] → String → F (More P α)

namespace Traversal

variable {F : (Shape → Type 1) → Type u} (op : Traversal F)

/-- A component comes with its original handle. A binding may move to
a shared word, and an independent root always uses its own reference. -/
def component {α t S} (b : F P) (name : String) (d : StorageData α t S)
    (original : d.inlineValue = none) : F (Extend P α S) :=
  letI : Storable α t S := ⟨d⟩
  have direct : codec α = none := by cases t <;> first | rfl | exact original
  op.map (op.atom b α name) fun (x, xs) =>
    (⟨x.offset, x.read, fun r => by
      have h := x.store r
      rw [direct] at h
      exact h⟩, xs)

/-- Walk products in declaration order. Record constructors only
rebuild the logical projections, so the next field sees the same cursor. -/
def extend (op : Traversal F) {P : Shape → Type 1} {α S} (b : F P) (name : String) :
    Components α S → F (Extend P α S)
  | .inline k =>
    op.component b name (t := .value k.ty)
      { ofShape := k.decode, store := fun r => k.bind (.direct r),
        components := some (.inline k) } rfl
  | .root t info read store =>
    op.component b name (t := t) { ofShape := read, store, info } rfl
  | .product l r =>
    op.map (op.extend (op.extend b name l) name r) fun (y, x, xs) => (x.pair y, xs)
  | .assemble make _ _ body =>
    op.map (op.extend b name body) fun (x, xs) => (x.map make, xs)
  | .copied v body =>
    op.map (op.extend b name body) fun (x, xs) =>
      (⟨x.offset, v.decode ∘ v.read ∘ x.read, fun r => v.bind (x.store r)⟩, xs)
  | .field key body => op.extend b (name ++ "." ++ key) body

def add (b : F P) (α : Type) {s S} [Storable α s S] (name : String) : F (More P α) :=
  let field := embedded α
  if field.parts.split then
    op.map (op.extend b name field.parts) fun (x, xs) =>
      (⟨x.offset, field.Handle, x.read, x.store, field.parts⟩, xs)
  else op.atom b α name

end Traversal

def Builder.traversal : Traversal Builder := ⟨@Builder.map, @Builder.atom⟩

end Omegyu.Std.Packing.Generic
