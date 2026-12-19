import Omegyu.Lang.Code
import Omegyu.Lang.Semantics

/-!
# Relocatable storage members

A binding describes the fields visible to a caller. Their meaning
is independent of the block chosen by the planner. A decoder and
a handle constructor must realize this meaning at every valid focus.
-/

namespace Omegyu

/-- A typed view of a logical value within a physical block. The setter
receives the existing block so it can preserve the other fields. -/
structure Focus (V : Ty → Type) (t : Ty) where
  block : Ty
  ref : Ref V (.value block)
  extract : Expr V block → Expr V t
  replace : Expr V block → Expr V t → Expr V block
  /-- A whole-block assignment can supply a fresh image without a load. -/
  overwrite : Option (Expr V t → Expr V block) := none

namespace Focus

variable {V : Ty → Type} {t : Ty}

def load (p : Focus V t) : Code V ι (Expr V t) := do
  val (p.extract (← p.ref.load))

def set (p : Focus V t) (x : Expr V t) : Code V ι Unit :=
  match p.overwrite with
  | some make => p.ref.set (make x)
  | none => do
    let x ← val x
    p.ref.set (p.replace (← p.ref.load) x)

/-- A focus implements a lens at the given evaluation context. The
physical block is static, so every updated image fits back at its base. -/
structure Models (p : Focus Ty.denote t) (c : Context)
    (read : p.block.denote → t.denote) (put : p.block.denote → t.denote → p.block.denote)
    (frame : p.block.denote → p.block.denote → Prop) : Prop where
  fixed : p.block.dynamic = false
  get : ∀ {e : Expr Ty.denote p.block} {w}, e.eval c = .ok w → (p.extract e).eval c = .ok (read w)
  set : ∀ {e : Expr Ty.denote p.block} {w} {v : Expr Ty.denote t} {x},
    e.eval c = .ok w → v.eval c = .ok x → (p.replace e v).eval c = .ok (put w x)
  overwrite : ∀ {make}, p.overwrite = some make →
    ∀ {v : Expr Ty.denote t} {x}, v.eval c = .ok x → ∀ w, (make v).eval c = .ok (put w x)
  same : ∀ w x, read (put w x) = x
  other : ∀ w x, frame w (put w x)

end Focus

namespace Binding

open Focus

variable {α β : Type} {S T : (Ty → Type) → Type}

abbrev Law (α : Type) (S : (Ty → Type) → Type) :=
  Context → S Ty.denote → (State → α) → (State → State → Prop) → Prop

/-- A load observes one field. A successful write replaces the
decoded parent with the specified update of its previous value. Both
hold in a contract with any installed value. -/
def updates (t : Ty) (decode : t.denote → β) (project : α → β)
    (handle : ∀ V, S V → Focus V t) (put : α → β → α) : Law α S :=
  fun c h get keep => ∀ (ι : Operand) (s : State) (ρ : Ty),
    (∃ x, decode x = project (get s) ∧ ∀ k : Expr Ty.denote t → Stmt Ty.denote ι ρ,
      ((handle _ h).load ρ k).run c s = (k (.var x)).run c s) ∧
    ∀ (e : Expr Ty.denote t) (x : t.denote), e.eval c = .ok x →
      ∀ k : Unit → Stmt Ty.denote ι ρ, ∃ post,
        ((handle _ h).set e ρ k).run c s = (k ()).run c post ∧
        get post = put (get s) (decode x) ∧ keep s post

def scalar (t : Ty) (decode : t.denote → α) : Law α (fun V => Focus V t) :=
  updates t decode id (fun _ => id) (fun _ x => x)

/-- Each component keeps the other component's entire decoded value. -/
def both (P : Law α S) (Q : Law β T) : Law (α × β) (fun V => S V × T V) :=
  fun c h get keep =>
    P c h.1 (fun s => (get s).1) (fun s u => keep s u ∧ (get u).2 = (get s).2) ∧
    Q c h.2 (fun s => (get s).2) (fun s u => keep s u ∧ (get u).1 = (get s).1)

/-- The decoded values must be in the image of the constructor.
No condition is imposed on values the decoder cannot produce. -/
def assembled (ctor : α → β) (fields : β → α) (body : Law α S) : Law β S :=
  fun c h get keep =>
    (∀ s, ctor (fields (get s)) = get s) ∧ body c h (fields ∘ get) keep

/-- The observations promised by a binding. A terminal member exposes
a readable and writable focus. A record must recover each component
of the product it wraps. -/
inductive Members : Type → ((Ty → Type) → Type) → Type 1 where
  | leaf {α : Type} (t : Ty) (decode : t.denote → α) : Members α (fun V => Focus V t)
  | product {α β : Type} {S T : (Ty → Type) → Type} (l : Members α S) (r : Members β T) :
      Members (α × β) (fun V => S V × T V)
  | record {α β : Type} {S : (Ty → Type) → Type} (ctor : α → β) (fields : β → α)
      (inverse : ∀ x, fields (ctor x) = x) (body : Members α S) : Members β S
  | view {α : Type} {S T : (Ty → Type) → Type} (expose : ∀ V, T V → S V)
      (body : Members α S) : Members α T

/-- The product rule adds all untouched siblings to the write guarantee. -/
def Members.law : {α : Type} → {S : (Ty → Type) → Type} → Members α S → Law α S
  | _, _, .leaf t decode => scalar t decode
  | _, _, .product l r => both l.law r.law
  | _, _, .record ctor fields _ body => assembled ctor fields body.law
  | _, _, .view expose body => fun c h => body.law c (expose _ h)

/-- A member law can be used with any implementation of the surrounding
view and any consequence of its frame. -/
def Supports (t : Ty) (decode : t.denote → α) (bind : Focus Ty.denote t → S Ty.denote)
    (P : Law α S) : Prop :=
  ∀ ⦃c : Context⦄ ⦃p : Focus Ty.denote t⦄ ⦃read put frame⦄ ⦃loc : Place (.value p.block)⦄,
    Models p c read put frame → p.ref.eval c = .ok loc →
    ∀ R : State → State → Prop,
      (∀ s u, frame (s.get loc) (u.get loc) → State.Kept loc s u → R s u) →
      P c (bind p) (fun s => decode (read (s.get loc))) R

end Binding

/-- A binding can be moved into any checked part of a storage block.
Custom implementations supply the same evidence as derived ones. -/
structure Binding (α : Type) (S : (Ty → Type) → Type) where
  ty : Ty
  decode : ty.denote → α
  bind : {V : Ty → Type} → Focus V ty → S V
  members : Omegyu.Binding.Members α S
  valid : Omegyu.Binding.Supports ty decode bind members.law

namespace Binding

variable {α : Type} {S : (Ty → Type) → Type}

def Satisfies (b : Binding α S) (P : Law α S) : Prop :=
  Supports b.ty b.decode b.bind P

theorem satisfies (b : Binding α S) : b.Satisfies b.members.law := b.valid

theorem supports_handle {T : (Ty → Type) → Type} {b : Binding α S} {P : Law α S}
    (h : b.Satisfies P) (wrap : ∀ V, S V → T V) (expose : ∀ V, T V → S V)
    (recover : ∀ V (p : Focus V b.ty), expose V (wrap V (b.bind p)) = b.bind p) :
    Supports b.ty b.decode (fun p => wrap _ (b.bind p)) (fun c t => P c (expose _ t)) := by
  intro c p read put frame loc model place keep weaken
  rw [recover]
  exact h model place keep weaken

/-- Use a custom handle representation. Only handles produced by this
binding must round-trip through the supplied projections. -/
def withHandle {T : (Ty → Type) → Type} (b : Binding α S) (wrap : ∀ V, S V → T V)
    (expose : ∀ V, T V → S V)
    (recover : ∀ V (p : Focus V b.ty), expose V (wrap V (b.bind p)) = b.bind p) : Binding α T where
  ty := b.ty
  decode := b.decode
  bind p := wrap _ (b.bind p)
  members := .view expose b.members
  valid := supports_handle b.satisfies wrap expose recover

end Binding

end Omegyu
