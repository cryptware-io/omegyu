import Omegyu.Std.Storage.Packing.Lane
import Omegyu.Logic.Kept
import Omegyu.Logic.Result

/-!
# Addressable fields of a shared value

A focus keeps the physical reference through every projection. The code
loads the block once and updates through the enclosing views in reverse
order. Records and array elements differ only in the starting focus.
-/

namespace Omegyu.Focus

open Std.Packing

variable {V : Ty → Type} {t a b : Ty}

def part {g : Group} (p : Part.Total g t) (r : Ref V (.value g.block.ty)) : Focus V t :=
  ⟨_, r, p.extract, p.replace, none⟩

def lane (l : Lane.Total t) (i : Expr V .u256) (r : Ref V (.value .u256)) : Focus V t :=
  ⟨_, r, l.extract i, l.replace i, none⟩

def direct (r : Ref V (.value t)) : Focus V t :=
  ⟨_, r, id, fun _ x => x, some id⟩

def left (m : Image a b) (p : Focus V m.ty) : Focus V a :=
  ⟨p.block, p.ref, fun w => m.left (p.extract w),
    fun w x => p.replace w (m.make x (m.right (p.extract w))), none⟩

def right (m : Image a b) (p : Focus V m.ty) : Focus V b :=
  ⟨p.block, p.ref, fun w => m.right (p.extract w),
    fun w x => p.replace w (m.make (m.left (p.extract w)) x), none⟩

variable {c : Context} {s : State} {ρ : Ty} {ι : Operand}

namespace Models

theorem left (m : Image a b) {p : Focus Ty.denote m.ty} {read put frame}
    (h : Models p c read put frame) :
    Models (p.left m) c (m.fst ∘ read) (fun w x => put w (m.join x (m.snd (read w))))
      (fun w w' => frame w w' ∧ m.snd (read w') = m.snd (read w)) where
  fixed := h.fixed
  get hw := m.left_eval (h.get hw)
  set hw hx := h.set hw (m.make_eval hx (m.right_eval (h.get hw)))
  overwrite := by intro make h; cases h
  same w _ := (congrArg m.fst (h.same w _)).trans (m.first _ _)
  other w _ := ⟨h.other _ _, (congrArg m.snd (h.same w _)).trans (m.second _ _)⟩

theorem right (m : Image a b) {p : Focus Ty.denote m.ty} {read put frame}
    (h : Models p c read put frame) :
    Models (p.right m) c (m.snd ∘ read) (fun w x => put w (m.join (m.fst (read w)) x))
      (fun w w' => frame w w' ∧ m.fst (read w') = m.fst (read w)) where
  fixed := h.fixed
  get hw := m.right_eval (h.get hw)
  set hw hx := h.set hw (m.make_eval (m.left_eval (h.get hw)) hx)
  overwrite := by intro make h; cases h
  same w _ := (congrArg m.snd (h.same w _)).trans (m.second _ _)
  other w _ := ⟨h.other _ _, (congrArg m.fst (h.same w _)).trans (m.first _ _)⟩

variable {p : Focus Ty.denote t} {read put frame} {loc : Place (.value p.block)}

theorem load_run (h : Models p c read put frame) (place : p.ref.eval c = .ok loc)
    (k : Expr Ty.denote t → Stmt Ty.denote ι ρ) :
    (p.load ρ k).run c s = (k (.var (read (s.get loc)))).run c s := by
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok place
  have get := h.get (e := .var (s.read p.ref.region p.ref.name path p.block)) rfl
  simp only [load, Code.bind_apply, Code.stmt, Ref.load, val, Stmt.run, State.get,
    Except.pure_eq, Except.ok_bind, resolved, get]

theorem set_run (h : Models p c read put frame) (place : p.ref.eval c = .ok loc)
    {e : Expr Ty.denote t} {x} (value : e.eval c = .ok x)
    (k : Unit → Stmt Ty.denote ι ρ) :
    (p.set e ρ k).run c s = (k ()).run c (s.set loc (put (s.get loc) x)) := by
  obtain ⟨path, resolved, rfl⟩ := Ref.eval_ok place
  have put' := h.set (v := .var x) (e := .var (s.read p.ref.region p.ref.name path p.block)) rfl rfl
  cases mode : p.overwrite with
  | some make =>
    have written := h.overwrite mode value (s.read p.ref.region p.ref.name path p.block)
    simp only [Focus.set, mode, Code.exec, Ref.set, Stmt.run, State.get, State.set,
      Except.pure_eq, Except.ok_bind, resolved, written]
  | none => simp only [Focus.set, mode, Code.bind_apply, Code.stmt, Code.exec, Ref.load, Ref.set, val,
      Stmt.run, State.get, State.set, Except.pure_eq, Except.ok_bind, resolved, value, put']

theorem set_fields (h : Models p c read put frame) (place : p.ref.eval c = .ok loc)
    {e : Expr Ty.denote t} {x} (value : e.eval c = .ok x)
    (k : Unit → Stmt Ty.denote ι ρ) :
    ∃ post, (p.set e ρ k).run c s = (k ()).run c post ∧
      read (post.get loc) = x ∧ frame (s.get loc) (post.get loc) ∧ State.Kept loc s post := by
  refine ⟨_, h.set_run place value k, ?_⟩
  have same : (s.set loc (put (s.get loc) x)).get loc = put (s.get loc) x :=
    State.read_write_same _ _ _ _ _ _ (Ty.fits_of_static _ _ h.fixed)
  rw [same]
  exact ⟨h.same _ _, h.other _ _, State.kept_write _ _ (List.prefix_refl _) _ _⟩

end Models
end Omegyu.Focus

namespace Omegyu.Binding

open Std.Packing

variable {α β : Type} {S T : (Ty → Type) → Type}

private theorem supports_leaf (t : Ty) (decode : t.denote → α) :
    Supports t decode id (scalar t decode) := by
  intro c p read put frame loc model place keep weaken ι s ρ
  refine ⟨⟨_, rfl, fun k => model.load_run place k⟩, ?_⟩
  intro e x hx k
  obtain ⟨post, run, same, kept, outside⟩ := model.set_fields (s := s) place hx k
  exact ⟨post, run, congrArg decode same, weaken _ _ kept outside⟩

def leaf (t : Ty) (decode : t.denote → α) : Binding α (fun V => Focus V t) :=
  ⟨t, decode, id, .leaf t decode, supports_leaf t decode⟩

theorem supports_product {l : Binding α S} {r : Binding β T} {P : Law α S} {Q : Law β T}
    (left : l.Satisfies P) (right : r.Satisfies Q) :
    let m := Image.pair l.ty r.ty
    Supports m.ty (fun x => (l.decode (m.fst x), r.decode (m.snd x)))
      (fun p => (l.bind (Focus.left m p), r.bind (Focus.right m p))) (both P Q) := by
  intro m c p read put frame loc model place keep weaken
  constructor
  · apply left (model.left m) place
    exact fun s u h kept => ⟨weaken s u h.1 kept, congrArg r.decode h.2⟩
  · apply right (model.right m) place
    exact fun s u h kept => ⟨weaken s u h.1 kept, congrArg l.decode h.2⟩

/-- The product supplies a decoder and both writable handles together.
Only a completely relocatable product can move into another block. -/
def product (l : Binding α S) (r : Binding β T) : Binding (α × β) (fun V => S V × T V) :=
  let m := Image.pair l.ty r.ty
  ⟨m.ty, fun x => (l.decode (m.fst x), r.decode (m.snd x)),
    (fun p => (l.bind (Focus.left m p), r.bind (Focus.right m p))),
    .product l.members r.members, supports_product l.satisfies r.satisfies⟩

def pair (l : Option (Binding α S)) (r : Option (Binding β T)) :
    Option (Binding (α × β) (fun V => S V × T V)) := do
  return product (← l) (← r)

theorem supports_record {b : Binding α S} {P : Law α S} (members : b.Satisfies P)
    (ctor : α → β) (fields : β → α) (inverse : ∀ x, fields (ctor x) = x) :
    Supports b.ty (ctor ∘ b.decode) b.bind (assembled ctor fields P) := by
  intro c p read put frame loc model place keep weaken
  refine ⟨fun s => congrArg ctor (inverse _), ?_⟩
  have law := members model place keep weaken
  change P c (b.bind p) (fun s => fields (ctor (b.decode (read (s.get loc))))) keep
  simpa only [inverse] using law

/-- A record constructor must expose every member again. -/
def record (ctor : α → β) (fields : β → α) (inverse : ∀ x, fields (ctor x) = x)
    (members : Option (Binding α S)) : Option (Binding β S) :=
  members.map fun m => ⟨m.ty, ctor ∘ m.decode, m.bind, .record ctor fields inverse m.members,
    supports_record m.satisfies ctor fields inverse⟩

def of (α : Type) {σ S} [Storable α σ S] (h : (Storable.members (α := α)).isSome = true) :
    Binding α S :=
  (Storable.members (α := α)).get h

def type? (α : Type) {σ S} [Storable α σ S] : Option Ty :=
  (Storable.members (α := α)).map (·.ty)

end Omegyu.Binding

namespace Omegyu.Components

variable {α β : Type} {S T : (Ty → Type) → Type}

/-- Adjacent inline subtrees coalesce. Independent roots preserve the
product and both of its projections for the enclosing record. -/
def pair (l : Components α S) (r : Components β T) :
    Components (α × β) (fun V => S V × T V) :=
  match Binding.pair l.binding r.binding with
  | some b => .inline b
  | none => .product l r

def record (ctor : α → β) (fields : β → α) (inverse : ∀ x, fields (ctor x) = x)
    (body : Components α S) : Components β S :=
  match Binding.record ctor fields inverse body.binding with
  | some b => .inline b
  | none => .assemble ctor fields inverse body

/-- A decomposable record contains an independent head between
potentially shareable members. A slot pin never exports a decomposition. -/
def split {α S} : Components α S → Bool
  | .product .. | .assemble .. | .copied .. => true
  | .field _ c => c.split
  | _ => false

end Omegyu.Components

namespace Omegyu.Storable

/-- A storage-only unsigned field. Prefer the canonical value
instance where one exists, including the 160-bit address type.
No nonstandard width becomes a public ABI type. -/
instance (priority := low - 1) bits {n : Nat} : StoragePlan (BitVec n) :=
  if h : n < 257 then
    let t := Ty.uint ⟨n, h⟩
    .accept (σ := .value t) (S := fun V => Focus V t)
      { ofShape := id, store := Focus.direct, inlineValue := some ⟨t, id⟩,
        components := some (.inline (Binding.leaf t id)) }
  else .reject

end Omegyu.Storable
