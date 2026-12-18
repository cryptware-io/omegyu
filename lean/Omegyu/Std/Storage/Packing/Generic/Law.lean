import Omegyu.Std.Storage.Packing.Generic.Placed
import Omegyu.Std.Storage.Packing.Reservation.Law

/-!
# Deciding whether to share a block

Compare the pending group's word count with that of the independent
fields. An equally compact group supplies a relocatable field handle,
including for a one-field wrapper.

Dropping a pin breaks `mem_reserve`. Reversing insertion breaks `reserve_sorted`.
Rejecting ties breaks `Pending.packed_iff`. Allowing a 257th bit breaks
`Plan.fixed_iff`. Discarding a matching record breaks `verify_iff`.
-/

namespace Omegyu.Std.Packing.Generic

theorem Pending.packed_iff {P : Shape → Type 1} (b : Pending P) :
    b.packed?.isSome = true ↔
      ∃ g : Group, g.parts = b.ranges.reverse ∧ g.count = slots b.stop ∧ g.count ≤ b.size := by
  unfold packed?
  simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq]
  split
  · next large =>
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨g, _, h, lt⟩
    exact Nat.not_le_of_gt large (h ▸ lt)
  · next small =>
    split
    · next valid =>
      exact iff_of_true rfl ⟨⟨_, _, valid.1, valid.2⟩, rfl, rfl, Nat.le_of_not_gt small⟩
    · next invalid =>
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨g, parts, count, _⟩
      apply invalid
      rw [← parts, ← count]
      exact ⟨g.fits, g.apart⟩

open Omegyu.Std.Packing.Reservation

theorem mem_reserve (x y : Interval) (xs : List Interval) :
    y ∈ reserve x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [reserve]
  | cons a as ih =>
    rw [reserve]
    split <;> simp only [List.mem_cons, ih, or_left_comm]

theorem reserve_sorted (x : Interval) {xs : List Interval}
    (sorted : xs.Pairwise fun a b => a.start ≤ b.start) :
    (reserve x xs).Pairwise fun a b => a.start ≤ b.start := by
  induction xs with
  | nil => simp [reserve]
  | cons y ys ih =>
    obtain ⟨before, after⟩ := List.pairwise_cons.mp sorted
    rw [reserve]
    split
    · next le =>
      refine .cons ?_ sorted
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le
      · exact Nat.le_trans le (before _ hz)
    · next lt =>
      refine .cons ?_ (ih after)
      intro z hz
      rcases (mem_reserve ..).mp hz with rfl | hz
      · exact Nat.le_of_not_ge lt
      · exact before _ hz

variable {P : Shape → Type 1} {α : Type} {s S} [Storable α s S]

/-- The first scalar must fit. Later scalars can use later words.
Overlapping reservations are checked when the row is built. -/
theorem Plan.fixed_iff (b : Plan P) (c : Column α) (name : String) (p : Nat) :
    (b.fixed c name p).isSome = true ↔ p % 256 + c.space.first.val ≤ 256 ∧
      p < 2 ^ 256 * 256 ∧ c.space.stop p ≤ 2 ^ 256 * 256 := by
  unfold Plan.fixed
  dsimp only
  split <;> simp_all

theorem verify_iff (r : Option (Record P)) (ok : Record P → Prop) [DecidablePred ok] :
    (verify r ok).isSome = true ↔ ∃ x, r = some x ∧ ok x := by
  cases r with
  | none => simp [verify]
  | some x =>
    by_cases h : ok x <;> simp [verify, h]

variable {Q : Shape → Type 1}

theorem Builder.finish_map (b : Builder P) (f : ∀ {σ}, P σ → Q σ) :
    (b.map f).finish = b.finish.map f := by
  unfold Builder.map Builder.finish Pending.packed? Pending.map
  dsimp only
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem Builder.seal_map (b : Builder P) (f : ∀ {σ}, P σ → Q σ) :
    (b.map f).seal = b.seal.map f := by
  unfold Builder.seal
  rw [finish_map]
  cases h : b.pending.ranges.isEmpty <;> simp [Builder.map, Pending.map, h] <;> rfl

theorem Column.attach_map (c : Column α) (b : Pending P) (name : String) (offset : Nat)
    (f : ∀ {σ}, P σ → Q σ) :
    c.attach (b.map f) name offset =
      (c.attach b name offset).map (fun (x, xs) => (x, f xs)) := by
  cases c with
  | separate => rfl
  | shared =>
    unfold Column.attach
    dsimp only [Pending.map]
    split <;> rfl

theorem Builder.atom_map (b : Builder P) (α : Type) {s S} [Storable α s S] (name : String)
    (f : ∀ {σ}, P σ → Q σ) :
    (b.map f).atom α name = (b.atom α name).map (fun (x, xs) => (x, f xs)) := by
  unfold atom
  cases Column.of α with
  | separate => rw [seal_map]; exact Column.attach_map _ _ _ _ f
  | shared H k side =>
    cases b with
    | mk d p flag =>
      let c : Column α := .shared H k side
      let b := Builder.mk d p flag
      let test := decide (p.stop % 256 = 0) || decide (p.stop % 256 + firstWidth k.ty > 256)
      change (if test then c.attach (b.map f).seal name 0
        else c.attach (p.map f) name p.stop) =
        (if test then c.attach b.seal name 0
        else c.attach p name p.stop).map (Q := More Q α) (fun (x, xs) => (x, f xs))
      rw [seal_map]
      split <;> exact Column.attach_map _ _ _ _ f

/-- Reinterpreting field handles must never influence the position of
a later field. The law includes metadata and the selected physical shape. -/
structure Traversal.Lawful {F : (Shape → Type 1) → Type u} (op : Traversal F) : Prop where
  map_id : ∀ {P} (b : F P), op.map b id = b
  map_map : ∀ {P Q R : Shape → Type 1} (b : F P) (f : ∀ {σ}, P σ → Q σ) (g : ∀ {σ}, Q σ → R σ),
    op.map (op.map b f) g = op.map b (fun xs => g (f xs))
  atom_map : ∀ {P Q : Shape → Type 1} (b : F P) (α : Type) {s S} [Storable α s S] (name : String)
    (f : ∀ {σ}, P σ → Q σ),
    op.atom (op.map b f) α name = op.map (op.atom b α name) (fun (x, xs) => (x, f xs))

theorem Builder.lawful : Builder.traversal.Lawful where
  map_id := by intros; rfl
  map_map := by intros; rfl
  atom_map := @Builder.atom_map

theorem Plan.lawful : Plan.traversal.Lawful where
  map_id := by intros; rfl
  map_map := by intros; rfl
  atom_map := by intros; rfl

theorem Plan.finish_map (b : Plan P) (f : ∀ {σ}, P σ → Q σ) :
    (b.map f).finish = b.finish.map (fun r => r.map f) := by
  unfold finish Plan.map
  dsimp only
  cases (b.fields b.reserved).2.build start 0 with
  | none => rfl
  | some r =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    split <;> rfl

namespace Traversal

variable {F : (Shape → Type 1) → Type u} {op : Traversal F} (law : op.Lawful)
include law

theorem extend_map {α S} (b : F P) (name : String) (c : Components α S)
    (f : ∀ {σ}, P σ → Q σ) :
    op.extend (op.map b f) name c = op.map (op.extend b name c) (fun (x, xs) => (x, f xs)) := by
  induction c generalizing P Q name with
  | inline | root =>
    rw [extend, extend]
    unfold component
    dsimp only
    rw [law.atom_map, law.map_map, law.map_map]
  | product l r ihl ihr =>
    rw [extend, extend, ihl, ihr, law.map_map, law.map_map]
  | assemble _ _ _ _ ih | copied _ _ ih =>
    rw [extend, extend, ih, law.map_map, law.map_map]
  | field key c ih => exact ih _ _ _

variable {A B C : Type} {X Y Z : (Ty → Type) → Type}

/-- Projecting a constructed record back to its components recovers
the entire layout, including its reader and write handles. -/
theorem extend_assemble (p : F P) (name : String) (c : Components A X)
    (ctor : A → B) (fields : B → A) (inverse : ∀ x, fields (ctor x) = x) :
    op.map (op.extend p name (.assemble ctor fields inverse c))
      (Q := Extend P A X) (fun (v, xs) => (v.map fields, xs)) = op.extend p name c := by
  rw [extend, law.map_map]
  simp only [View.map, Function.comp_def, inverse]
  exact law.map_id _

/-- Association affects only the nesting of the projected values and
handles. In particular the equality also holds with later reservations. -/
theorem extend_assoc (p : F P) (name : String)
    (a : Components A X) (b : Components B Y) (c : Components C Z) :
    op.map (op.extend p name (.product (.product a b) c))
        (Q := Extend P (A × B × C) (fun V => X V × Y V × Z V))
        (fun (v, xs) => (v.assoc, xs)) =
      op.extend p name (.product a (.product b c)) := by
  simp only [extend, extend_map law, law.map_map]
  rfl

end Traversal

namespace Plan

/-- An interval is allowed to leave gaps on either side. The field
must avoid every reservation and keep each scalar within one word. -/
def Fits (rs : List Interval) (s : Space) (p e : Nat) : Prop :=
  ∃ a, s.Legal p rs a ∧ a.stop ≤ e

/-- The order of exposed components, independently of how a traversal
selects the offsets and groups fields into physical blocks. A product
may use any cut between its two children. -/
def Room (rs : List Interval) : {α : Type} → {S : (Ty → Type) → Type} →
    Components α S → Nat → Nat → Prop
  | _, _, .inline k, p, e =>
    let space := if Image.empty (layout k.ty).side then Space.value k.ty
      else Space.independent k.ty.size
    Fits rs space p e
  | _, _, .root t .., p, e => Fits rs (.independent t.span) p e
  | _, _, .product l r, p, e => ∃ mid, Room rs l p mid ∧ Room rs r mid e
  | _, _, .assemble _ _ _ inner, p, e => Room rs inner p e
  | _, _, .copied _ inner, p, e => Room rs inner p e
  | _, _, .field _ inner, p, e => Room rs inner p e

theorem Fits.earlier {rs : List Interval} {s : Space} {p q e : Nat}
    (h : Fits rs s p e) (before : q ≤ p) : Fits rs s q e := by
  obtain ⟨a, ⟨lo, room⟩, hi⟩ := h
  exact ⟨a, ⟨Nat.le_trans before lo, room⟩, hi⟩

theorem Room.earlier {rs : List Interval} {α S} {c : Components α S} {p q e : Nat}
    (h : Room rs c p e) (before : q ≤ p) : Room rs c q e := by
  induction c generalizing p q e with
  | inline | root =>
    rw [Room] at h ⊢
    exact Fits.earlier h before
  | product l r left =>
    obtain ⟨mid, a, b⟩ := h
    exact ⟨mid, left a before, b⟩
  | assemble _ _ _ _ ih | copied _ _ ih | field _ _ ih => exact ih h before

variable {rs : List Interval} (sorted : rs.Pairwise fun x y => x.start ≤ y.start)
include sorted

theorem atom_le_iff (b : Plan P) (α : Type) {s S} [Storable α s S] (name : String) (e : Nat) :
    ((b.atom α name).fields rs).1 ≤ e ↔ Fits rs (Column.of α).space (b.fields rs).1 e := by
  let c := (Column.of α).space
  let p := (b.fields rs).1
  change (c.available p rs).stop ≤ e ↔ _
  constructor
  · exact fun room => ⟨_, c.available_legal p sorted, room⟩
  · rintro ⟨a, h, room⟩
    exact Nat.le_trans (Space.earliest h).2 room

/-- The cursor chosen for any subtree meets a budget if and only if
some legal ordered placement meets it. The starting plan and the
sorted list of reservations, including later pins, are arbitrary. -/
theorem extend_le_iff {α S} (b : Plan P) (name : String) (c : Components α S) (e : Nat) :
    ((traversal.extend b name c).fields rs).1 ≤ e ↔ Room rs c (b.fields rs).1 e := by
  induction c generalizing P name e with
  | @inline α S k =>
    letI : Storable α (.value k.ty) S :=
      ⟨{ ofShape := k.decode, store := fun r => k.bind (.direct r),
         components := some (.inline k) }⟩
    change ((b.atom α name).fields rs).1 ≤ e ↔ _
    rw [atom_le_iff sorted, Room]
    change Fits rs (if h : Image.empty (layout k.ty).side = true then
      Column.shared S k h else Column.direct α).space (b.fields rs).1 e ↔ _
    split <;> rfl
  | @root α S t info read store =>
    letI : Storable α t S := ⟨{ ofShape := read, store, info }⟩
    change ((b.atom α name).fields rs).1 ≤ e ↔ _
    rw [atom_le_iff sorted]
    rfl
  | product l r left right =>
    rw [Room, Traversal.extend]
    change ((traversal.extend (traversal.extend b name l) name r).fields rs).1 ≤ e ↔ _
    rw [right]
    constructor
    · exact fun fit => ⟨_, (left b name _).mp (Nat.le_refl _), fit⟩
    · rintro ⟨mid, fits, fit⟩
      exact fit.earlier ((left b name mid).mpr fits)
  | assemble _ _ _ _ ih | copied _ _ ih => exact ih b name e
  | field key c ih => exact ih b (name ++ "." ++ key) e

end Plan

end Omegyu.Std.Packing.Generic
