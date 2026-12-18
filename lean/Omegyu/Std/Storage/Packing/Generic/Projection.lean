import Omegyu.Std.Storage.Packing.Generic.Declaration
import Omegyu.Logic.Storage

/-!
# Observable record fields

Read the columns of a layout independently of a record constructor and
its public getters. The installed storage plan must expose the same
values and handles through the named projections. Check all reference
types, including symbolic variables and evaluated values.
-/

namespace Omegyu.Std.Packing.Generic

/-- The observable product uses the same order as `More`, newest member first. -/
structure Projection (σ : Shape) where
  Values : Type
  Handles : (Ty → Type) → Type
  read : σ.denote → Values
  store : {V : Ty → Type} → Ref V σ → Handles V

variable {A : Type} {position : A → Anchor} {P : Shape → Type 1} {σ : Shape}

variable {α : Type} {S : (Ty → Type) → Type}

def Projection.empty : Projection σ :=
  ⟨Unit, fun _ => Unit, fun _ => (), fun _ => ()⟩

def Projection.member (p : Projection σ) (read : σ.denote → α)
    (store : ∀ {V}, Ref V σ → S V) : Projection σ :=
  ⟨α × p.Values, fun V => S V × p.Handles V,
    fun w => (read w, p.read w), fun r => (store r, p.store r)⟩

namespace Location

variable {t : Shape}

theorem fits (path : Location σ t) : path.base + t.span ≤ σ.span := by
  obtain ⟨base, read, ref, place, route⟩ := path
  dsimp only
  induction route with
  | root => simp only [Nat.zero_add, Nat.le_refl]
  | left _ ih =>
    rw [Shape.span] at ih
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) ih
  | right _ ih =>
    rw [Shape.span] at ih
    rw [Nat.add_assoc]
    exact ih

theorem view (path : Location σ t) (s : State) (p : Place σ) :
    path.read (s.view p) = s.view (path.place p) := by
  obtain ⟨base, read, ref, place, route⟩ := path
  dsimp only
  induction route with
  | root => rfl
  | left _ ih => exact congrArg Prod.fst ih
  | right _ ih => exact congrArg Prod.snd ih

theorem eval (path : Location σ t) {c : Context} {r : Ref Ty.denote σ} {p : Place σ}
    (resolved : r.eval c = .ok p) : (path.ref r).eval c = .ok (path.place p) := by
  obtain ⟨base, read, ref, place, route⟩ := path
  dsimp only
  induction route with
  | root => exact resolved
  | left path ih | right path ih =>
    obtain ⟨steps, found, loc⟩ := Ref.eval_ok ih
    simp only [loc, Ref.eval, Ref.fst, Ref.snd, Path.eval, found]
    rfl

end Location

namespace Projection

/-- A field with its own storage instance uses that instance for both
observations at the selected path. -/
def native (p : Projection σ) (α : Type) {s S} [Storable α s S]
    (path : Location σ s) : Projection σ :=
  p.member (α := α) (S := S) (fun w => Storable.ofShape (path.read w))
    fun r => Storable.store α (path.ref r)

def whole (p : Projection σ) (b : Binding α S)
    (path : Location σ (.value b.ty)) : Projection σ :=
  p.member (S := S) (fun w => b.decode (path.read w))
    fun r => b.bind (.direct (path.ref r))

def shared (p : Projection σ) (b : Binding α S) {g : Group} (part : Part.Total g b.ty)
    (path : Location σ (.value g.block.ty)) : Projection σ :=
  p.member (S := S) (fun w => b.decode (part.read (path.read w)))
    fun r => b.bind (.part part (path.ref r))

end Projection

def Declaration.projection (d : Declaration position P) (xs : P σ) : Projection σ :=
  d.fold (F := fun Q => Q σ → Projection σ) (fun _ => .empty)
    (fun {_} before _ {_ _} [_] _ _ pair =>
      (before pair.2).member (S := pair.1.Result) pair.1.read pair.1.store) xs

/-- The installed decoder and handles expose the same projections
as the typed fields at every state and every reference. -/
def Projection.Agrees (p : Projection σ) (plan : StoragePlan α) (S : (Ty → Type) → Type)
    (values : α → p.Values) (handles : ∀ {V}, S V → p.Handles V) : Prop :=
  ∃ d : StorageData α σ S, plan = StoragePlan.accept d ∧
    (∀ w, values (d.ofShape w) = p.read w) ∧
    (∀ {V} (r : Ref V σ), handles (d.store r) = p.store r)

theorem Projection.Agrees.checked {p : Projection σ}
    {values : α → p.Values} {handles : ∀ {V}, S V → p.Handles V}
    {ok : Prop} [Decidable ok] {f : ok → StoragePlan α} (h : ok)
    (good : p.Agrees (f h) S values handles) :
    p.Agrees (if a : ok then f a else .reject) S values handles := by
  rwa [dite_eq_left h]

namespace Projection

variable {p : Projection σ} {plan : StoragePlan α}
  {values : α → p.Values} {handles : ∀ {V}, S V → p.Handles V}
  {d : StorageData α σ S}

/-- Any actual selection of these operations has the certified behavior. -/
theorem Agrees.observe (h : p.Agrees plan S values handles) (selected : plan = .accept d) :
    (∀ w, values (d.ofShape w) = p.read w) ∧
    (∀ {V} (r : Ref V σ), handles (d.store r) = p.store r) := by
  obtain ⟨actual, installed, laws⟩ := h
  have eq : StoragePlan.accept actual = StoragePlan.accept d := installed.symm.trans selected
  unfold StoragePlan.accept at eq
  cases eq
  exact laws

variable [i : Storable α σ S]

theorem Agrees.read (h : p.Agrees (StoragePlan.resolved (i := i)) S values handles)
    (st : State) (loc : Place σ) : values (st.as α loc) = p.read (st.view loc) :=
  (h.observe (d := i.data) rfl).1 _

theorem Agrees.store (h : p.Agrees (StoragePlan.resolved (i := i)) S values handles)
    {V} (r : Ref V σ) : handles (Storable.store α r) = p.store r :=
  (h.observe (d := i.data) rfl).2 r

end Projection

end Omegyu.Std.Packing.Generic
