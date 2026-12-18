import Omegyu.Dsl.Deriving
import Omegyu.Std.Storage.Packing.Focus.Law
import Omegyu.Logic.Kept

/-!
# Laws of Lean types in storage

What a state holds at a place as a Lean value (`State.as`) after a write
changes in the part written only: a write outside the place keeps the
value; a write at a value's place makes it the value written; a write
inside the structure a key maps to updates the function at that key
(`Function.update`), and one inside an element of a list sets the list at
that index.  Products use the same decoder and projections
as records. The two projections of a shared pair inherit each component's
write law, preserving the other component's entire value. For separate
physical shapes the corresponding laws are `State.view_set_fst` and
`State.view_set_snd`.

A key's conversion must be exact for the update to be at the key the code
wrote (`Value.Exact`): `String` is not, since bytes that are no UTF-8 read
back as the empty string.

The proofs reject the following well-typed changes to storage instances.

* On 2026-12-15, discarding a successful child in `StoragePlan.bind`
  broke `bind_accept_iff`. Rejecting an intermediate zero-slot gap
  broke `bind_assoc`. Dropping a successful handle from an independently
  shaped plan broke `lift_valid_iff`.
* Decoding a constant in the whole value instance breaks the installed
  load and set laws in `Std/Storage/Packing/Indexed/Law.lean`.
* `Storable.map` reading every key at the zero word
  (`ofShape f _ := ofShape (f τ.zero)`): `as_map` fails;
* Reading the generated pair's second component from a blank shape
  breaks `as_pair`. Dropping the second binding breaks `Binding.prod_satisfies`.
* On 2026-12-15, dropping the first element in `Entries.direct`
  (`Std/Storage/Packing/Sequence.lean`) breaks `as_list` and `as_set_item`.
  Reversing `Entries.array` breaks `as_array` and `as_set_array_item`.
* `State.as` reading at the root named `""` instead of the place's:
  `as_set_of_not_within`, `as_value`, `as_list` and `as_set_item` fail.

The single-place laws use `view_set_same` and `Kept.as_update_of_fits`.
The latter uses `Kept.view` to cover arbitrarily many writes. Reading
every key at zero fails `as_map`, which these mapping laws use.
-/

namespace Omegyu

namespace StoragePlan

variable {α β γ : Type} {σ : Shape} {S : (Ty → Type) → Type}

/-- A parent receives exactly the child's decoder and reference. For a
successful parent there must be a successful child with that evidence. -/
theorem bind_accept_iff (p : StoragePlan α)
    (f : ∀ {s T}, [Storable α s T] → StoragePlan β) (d : StorageData β σ S) :
    p.bind f = accept d ↔
      ∃ (s : Shape) (T : (Ty → Type) → Type) (i : Storable α s T),
        p = ⟨s, some T, i⟩ ∧ @f s T i = accept d := by
  constructor
  · intro h
    obtain ⟨s, _ | T, i⟩ := p
    · cases h
    · exact ⟨s, T, i, rfl, h⟩
  · rintro ⟨s, T, i, rfl, h⟩
    exact h

/-- Grouping the inner or the outer layers first preserves the entire
plan, including the selected operations and rejection. -/
theorem bind_assoc (p : StoragePlan α)
    (f : ∀ {s T}, [Storable α s T] → StoragePlan β)
    (g : ∀ {s T}, [Storable β s T] → StoragePlan γ) :
    (p.bind f).bind g = p.bind (fun {s T} [i : Storable α s T] => (@f s T i).bind g) := by
  obtain ⟨s, _ | T, i⟩ := p <;> rfl

/-- A deterministic outer shape still needs a usable child. -/
theorem lift_valid_iff (p : StoragePlan α)
    (f : ∀ {R}, [Storable α p.shape R] → (T : (Ty → Type) → Type) × Storable β σ T) :
    (p.lift σ f).handle.isSome = true ↔ p.handle.isSome = true := by
  obtain ⟨s, _ | T, i⟩ := p <;> rfl

end StoragePlan

/-- A Lean type whose conversions are inverse to each other, so that its
values and the language's are the same: what a key needs for the update
laws. -/
class Value.Exact (α : Type) {τ : Ty} [Value α τ] : Prop where
  of_to : ∀ x : α, ofVal (toVal x) = x
  to_of : ∀ x : τ.denote, toVal (ofVal x : α) = x

namespace Value.Exact

instance val (τ : Ty) : Value.Exact (Val τ) := ⟨fun _ => rfl, fun _ => rfl⟩
instance bool : Value.Exact Bool := ⟨fun _ => rfl, fun _ => rfl⟩
instance address : Value.Exact Address := ⟨fun _ => rfl, fun _ => rfl⟩
instance u256 : Value.Exact U256 := ⟨fun _ => rfl, fun _ => rfl⟩
instance u128 : Value.Exact (BitVec 128) := ⟨fun _ => rfl, fun _ => rfl⟩
instance u64 : Value.Exact (BitVec 64) := ⟨fun _ => rfl, fun _ => rfl⟩
instance u32 : Value.Exact (BitVec 32) := ⟨fun _ => rfl, fun _ => rfl⟩
instance u16 : Value.Exact (BitVec 16) := ⟨fun _ => rfl, fun _ => rfl⟩
instance u8 : Value.Exact (BitVec 8) := ⟨fun _ => rfl, fun _ => rfl⟩
instance bytes : Value.Exact (List UInt8) := ⟨fun _ => rfl, fun _ => rfl⟩

end Value.Exact

/-- At the key updated, the value given. -/
@[simp] theorem _root_.Function.update_self {κ β : Type} [DecidableEq κ] (f : κ → β) (k : κ)
    (x : β) : Function.update f k x k = x := by
  simp [Function.update]

/-- At another key, the function's value. -/
@[simp] theorem _root_.Function.update_of_ne {κ β : Type} [DecidableEq κ] {f : κ → β} {k k' : κ}
    (other : k' ≠ k) (x : β) : Function.update f k x k' = f k' := by
  simp [Function.update, other]

/-- A pair may be discarded on a tag change exactly when both of
its fields may be discarded. This is independent of their widths. -/
theorem Storable.replaceable_prod {α β : Type} {σ ρ : Shape} {S R : (Ty → Type) → Type}
    [Storable α σ S] [Storable β ρ R] :
    Storable.replaceable (α × β) = true ↔
      Storable.replaceable α = true ∧ Storable.replaceable β = true := by
  change (Storable.replaceable α && (Storable.replaceable β && true)) = true ↔ _
  simp

namespace State

variable (s : State)

open Std.Packing in
/-- Read the selected image before decoding the public value. -/
@[simp] theorem as_value {α : Type} {τ : Ty} [Value α τ]
    (p : Place (stored τ).schema.access.storage) :
    s.as α p = ofVal ((stored τ).schema.access.decode (s.view p)) := rfl

/-- A function's mapping holds at a key what the structure the key's words
map to holds. -/
@[simp] theorem as_map {κ β : Type} {τ : Ty} {σ : Shape} {S : (Ty → Type) → Type} [Value κ τ]
    [Storable β σ S] (p : Place (.map τ σ)) (k : κ) :
    s.as (κ → β) p k = s.as β (p.get (toVal k)) := rfl

/-- Both components are read through the actual fields of the installed
layout, including when they share a word. -/
theorem as_pair {α β : Type} {σ ρ : Shape} {S R : (Ty → Type) → Type} [Storable α σ S]
    [Storable β ρ R] (p : Place (Prod.Groups.record α β).shape) :
    let fields := (Prod.Groups.record α β).get
    s.as (α × β) p = (fields.2.1.read (s.view p), fields.1.read (s.view p)) := by
  have read := (Prod.Groups.projections (α := α) (β := β)).read s p
  exact congrArg (fun x => (x.2.1, x.1)) read

/-- A directly addressed list holds its elements below the count, in order. -/
theorem as_list {α : Type} {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S]
    (p : Place (.list σ)) :
    letI := (Std.Packing.Entries.direct α).list
    s.as (List α) p
      = (List.range (s.get p.count).toNat).map fun i => s.as α (p.item (BitVec.ofNat 256 i)) := by
  exact List.map_map (l := List.range (s.get p.count).toNat)
    (f := fun i => s.view (p.item (BitVec.ofNat 256 i))) (g := Storable.ofShape (α := α))

theorem as_array {α : Type} {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S]
    (p : Place (.list σ)) :
    letI := (Std.Packing.Entries.direct α).array
    s.as (Array α) p =
      ((List.range (s.get p.count).toNat).map fun i => s.as α (p.item (BitVec.ofNat 256 i))).toArray :=
  congrArg List.toArray (as_list s p)

variable {τ : Ty} {w : Place (.value τ)} (v : τ.denote)

/-- A write outside a place keeps the Lean value it holds. -/
theorem as_set_of_not_within {α : Type} {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S]
    (q : Place σ) (outside : ¬w.Within q) : (s.set w v).as α q = s.as α q := by
  simp only [as, view_set_of_not_within s v q outside]

/-- After a write at a value's place, the place holds the Lean value of
the words written. -/
theorem as_set_same {α : Type} {S} [Storable α (.value τ) S] (fits : τ.Fits v) :
    (s.set w v).as α w = Storable.ofShape v :=
  congrArg Storable.ofShape (State.view_set_same v s fits)

/-- Replacing an entire subtree preserves all other keys. The key
encoding has to distinguish the two keys being compared. -/
theorem Kept.as_update_of_fits {κ β : Type} {τκ : Ty} {σ : Shape} {S : (Ty → Type) → Type}
    [Value κ τκ] [Value.Exact κ] [DecidableEq κ] [Storable β σ S]
    {p : Place (.map τκ σ)} {k : κ} {s u : State} {x : β}
    (frame : Kept (p.get (toVal k)) s u) (value : u.as β (p.get (toVal k)) = x)
    (fits : τκ.Fits (toVal k)) (k' : κ) (fits' : τκ.Fits (toVal k')) :
    u.as (κ → β) p k' = Function.update (s.as (κ → β) p) k x k' := by
  by_cases same : k' = k
  · subst k'
    rw [Function.update_self, as_map, value]
  · rw [Function.update_of_ne same, as_map, as_map]
    apply congrArg Storable.ofShape
    apply frame.view
    intro _ _ other inside
    apply same
    have step := Place.step_eq_of_within rfl rfl other inside
    simp only [Step.key.injEq] at step
    have words := Ty.encode_injective τκ fits' fits step
    rw [← Value.Exact.of_to (α := κ) (τ := τκ) k', ← Value.Exact.of_to (α := κ) (τ := τκ) k,
      words]

/-- Static keys fit at every argument, yielding equality of functions. -/
theorem Kept.as_update {κ β : Type} {τκ : Ty} {σ : Shape} {S : (Ty → Type) → Type}
    [Value κ τκ] [Value.Exact κ] [DecidableEq κ] [Storable β σ S]
    {p : Place (.map τκ σ)} {k : κ} {s u : State} {x : β}
    (frame : Kept (p.get (toVal k)) s u) (value : u.as β (p.get (toVal k)) = x)
    (static : τκ.dynamic = false) :
    u.as (κ → β) p = Function.update (s.as (κ → β) p) k x := by
  funext k'
  exact frame.as_update_of_fits value (Ty.fits_of_static τκ _ static) k'
    (Ty.fits_of_static τκ _ static)

/-- A write inside the structure a key maps to updates the function at the
key only, when the key's conversion is exact and its type static. -/
theorem as_set_get {κ β : Type} {τκ : Ty} {σ : Shape} {S : (Ty → Type) → Type} [Value κ τκ]
    [Value.Exact κ] [DecidableEq κ] [Storable β σ S] {p : Place (.map τκ σ)} {k : κ}
    (static : τκ.dynamic = false) (inside : w.Within (p.get (toVal k))) :
    (s.set w v).as (κ → β) p
      = Function.update (s.as (κ → β) p) k ((s.set w v).as β (p.get (toVal k))) := by
  have frame : Kept w s (s.set w v) := kept_write w s (List.prefix_refl _) τ v
  exact (frame.lift inside).as_update rfl static

/-- A write inside the structure a key maps to updates the function at the
key only, among the keys whose words fit (`Ty.Fits`), when the key's
conversion is exact: keys of any type, as `as_set_get` has it for static
ones. -/
theorem as_set_get_of_fits {κ β : Type} {τκ : Ty} {σ : Shape} {S : (Ty → Type) → Type}
    [Value κ τκ] [Value.Exact κ] [DecidableEq κ] [Storable β σ S] {p : Place (.map τκ σ)}
    {k : κ} (fits : τκ.Fits (toVal k)) (inside : w.Within (p.get (toVal k))) (k' : κ)
    (fits' : τκ.Fits (toVal k')) :
    (s.set w v).as (κ → β) p k'
      = Function.update (s.as (κ → β) p) k ((s.set w v).as β (p.get (toVal k))) k' := by
  have frame : Kept w s (s.set w v) := kept_write w s (List.prefix_refl _) τ v
  exact (frame.lift inside).as_update_of_fits rfl fits k' fits'

/-- A write inside the element of a list at an index sets the list at that
index only. -/
theorem as_set_item {α : Type} {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S]
    {p : Place (.list σ)} {j : U256} (inside : w.Within (p.item j)) :
    letI := (Std.Packing.Entries.direct α).list
    (s.set w v).as (List α) p = (s.as (List α) p).set j.toNat ((s.set w v).as α (p.item j)) := by
  simp only [as, view_set_item v s inside, Storable.ofShape,
    Std.Packing.Entries.direct]
  exact List.map_set ..

/-- Updating an element's contents at any depth leaves its siblings unchanged. -/
theorem as_set_array_item {α : Type} {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S]
    {p : Place (.list σ)} {j : U256} (inside : w.Within (p.item j)) :
    letI := (Std.Packing.Entries.direct α).array
    (s.set w v).as (Array α) p =
      (s.as (Array α) p).setIfInBounds j.toNat ((s.set w v).as α (p.item j)) := by
  apply Array.toList_inj.mp
  rw [Array.toList_setIfInBounds]
  exact as_set_item s v inside

end State

/-- The binding actually selected for a pair supports both component
laws. Each component keeps its sibling even in a shared word. -/
theorem Binding.prod_satisfies {α β : Type} {σ ρ : Shape} {S R : (Ty → Type) → Type}
    [Storable α σ S] [Storable β ρ R]
    {l : Binding α (Prod.Groups.record α β).get.2.1.Result}
    {r : Binding β (Prod.Groups.record α β).get.1.Result}
    {P : Law α (Prod.Groups.record α β).get.2.1.Result}
    {Q : Law β (Prod.Groups.record α β).get.1.Result}
    (first : (Prod.Groups.record α β).get.2.1.members = some l)
    (second : (Prod.Groups.record α β).get.1.members = some r)
    (left : l.Satisfies P) (right : r.Satisfies Q) :
    ∃ b, Storable.members (α := α × β) = some b ∧ b.Satisfies (both P Q) := by
  let fs := (Prod.Groups.record α β).get
  change ∃ b, (Components.record (fun p : α × β => (p.1, p.2)) id (fun _ => rfl)
    (Components.pair (.field "fst" fs.2.1.components) (.field "snd" fs.1.components))).binding =
      some b ∧ b.Satisfies (both P Q)
  rw [Components.record_binding, Components.pair_binding]
  change ∃ b, record id id (fun _ => rfl)
    (pair fs.2.1.members fs.1.members) = some b ∧ b.Satisfies (both P Q)
  dsimp only [fs]
  rw [first, second]
  exact record_satisfies (product_satisfies left right) id id (fun _ => rfl)

end Omegyu
