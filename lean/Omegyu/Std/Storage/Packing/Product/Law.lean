import Omegyu.Std.Storage.Packing.Product.Order

/-!
# Regrouping ordered fields

A tuple contributes its members at the current bit position. Its closing
parenthesis adds no padding. Compare a nested product followed by a suffix
with the same fields in order, starting at any cursor and with any previous
word contents. A leaf can have any format, including a choice, an array
head or a checked child index.
-/

namespace Omegyu.Std.Packing.Fields

/-- Removing product boundaries preserves leaf order. The two functions
reassociate the source values and the separately stored components.
The suffix lets us describe a subgroup in the middle of a larger product. -/
inductive Flatten : {as bs cs : List Ty} → (xs : Fields as) → (ys : Fields bs) →
    (zs : Fields cs) → (Values as → Values bs → Values cs) →
    (Values xs.sides → Values ys.sides → Values zs.sides) → Prop where
  | nil {bs} (ys : Fields bs) : Flatten .nil ys ys (fun _ y => y) (fun _ b => b)
  | leaf {t as bs cs} {xs : Fields as} {ys : Fields bs} {zs : Fields cs} {join side}
      (f : Format t) (rest : Flatten xs ys zs join side) :
      Flatten (.cons f xs) ys (.cons f zs)
        (fun x y => (x.1, join x.2 y)) (fun a b => (a.1, side a.2 b))
  | group {ts as bs cs ds} {fs : Fields ts} {xs : Fields as} {ys : Fields bs}
      {zs : Fields cs} {out : Fields ds} {join side front first}
      (names : List String) (rest : Flatten xs ys zs join side)
      (inner : Flatten fs zs out front first) :
      Flatten (.cons (fs.tuple names) xs) ys out
        (fun x y => front x.1 (join x.2 y)) (fun a b => first a.1 (side a.2 b))

variable {as bs cs : List Ty} {xs : Fields as} {ys : Fields bs} {zs : Fields cs}
  {join : Values as → Values bs → Values cs}
  {side : Values xs.sides → Values ys.sides → Values zs.sides}

/-- Compare actual formats, including failed range checks and reads
from arbitrary initial data, without assuming a particular alignment. -/
structure Equivalent (xs : Fields as) (ys : Fields bs) (zs : Fields cs)
    (join : Values as → Values bs → Values cs)
    (side : Values xs.sides → Values ys.sides → Values zs.sides) : Prop where
  stop : ∀ p, zs.stop p = ys.stop (xs.stop p)
  size : Values.size zs.sides = Values.size xs.sides + Values.size ys.sides
  fits : ∀ x y, zs.Fits (join x y) ↔ xs.Fits x ∧ ys.Fits y
  put : ∀ p x y w, zs.put p (join x y) w = ys.put (xs.stop p) y (xs.put p x w)
  save : ∀ x y, zs.save (join x y) = side (xs.save x) (ys.save y)
  read : ∀ p w a b, zs.read p w (side a b) = join (xs.read p w a) (ys.read (xs.stop p) w b)

theorem Flatten.correct (h : Flatten xs ys zs join side) :
    Equivalent xs ys zs join side := by
  induction h with
  | nil ys =>
    refine ⟨fun _ => rfl, ?_, ?_, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    · simp [sides, Values.size]
    · simp [Fits]
  | leaf f _ ih =>
    constructor
    · exact fun p => ih.stop (f.stop p)
    · simp only [sides, Values.size, ih.size, Nat.add_assoc]
    · rintro ⟨x, xs⟩ y
      simp only [Fits, ih.fits, and_assoc]
    · rintro p ⟨x, xs⟩ y w
      exact ih.put _ _ _ _
    · rintro ⟨x, xs⟩ y
      simp only [save, ih.save]
      rfl
    · rintro p w ⟨a, as⟩ b
      simp only [read, stop, ih.read]
  | group names _ _ tail head =>
    constructor
    · intro p
      rw [head.stop, tail.stop]
      rfl
    · rw [head.size, tail.size, ← Nat.add_assoc]
      rfl
    · rintro ⟨x, xs⟩ y
      rw [head.fits, tail.fits, ← and_assoc]
      rfl
    · rintro p ⟨x, xs⟩ y w
      rw [head.put, tail.put]
      rfl
    · rintro ⟨x, xs⟩ y
      rw [head.save, tail.save]
      rfl
    · rintro p w ⟨a, as⟩ b
      erw [head.read, tail.read]
      rfl

/-- All groupings with the same expansion occupy the same number of
storage words, including any side components. -/
theorem Flatten.storage_size {join : Values as → Values [] → Values cs}
    {side : Values xs.sides → Values (Fields.nil.sides) → Values zs.sides}
    (h : Flatten xs .nil zs join side) (left right : List String) :
    (xs.tuple left).storage.size = (zs.tuple right).storage.size := by
  have same : zs.stop 0 = xs.stop 0 := h.correct.stop 0
  have sidesEq : Values.size zs.sides = Values.size xs.sides := h.correct.size
  rw [Format.storage, Format.storage, (xs.tuple left).image.size, (zs.tuple right).image.size,
    (xs.tuple left).block.size, (zs.tuple right).block.size]
  change slots (xs.stop 0) + Values.size xs.sides = slots (zs.stop 0) + Values.size zs.sides
  rw [same, sidesEq]

/-- Every default product has such an expansion. No associativity
witness is required from the author of a contract. -/
theorem layouts_flatten (ts tail : List Ty) :
    ∃ join side, Flatten (layouts ts) (layouts tail) (layouts (leaves ts tail)) join side := by
  cases ts with
  | nil => exact ⟨_, _, .nil _⟩
  | cons t ts =>
    obtain ⟨join, side, rest⟩ := layouts_flatten ts tail
    cases t with
    | tuple fs names =>
      obtain ⟨front, first, inner⟩ := layouts_flatten fs (leaves ts tail)
      exact ⟨_, _, .group names rest inner⟩
    | _ => exact ⟨_, _, .leaf _ rest⟩
termination_by sizeOf ts
decreasing_by all_goals simp; omega

/-- Matching leaves suffice for equality of the cursor at *every*
alignment and equality of the complete storage word count. -/
theorem layout_regroup {xs ys : List Ty} (left right : List String)
    (same : leaves xs [] = leaves ys []) :
    (layout (.tuple xs left)).stop = (layout (.tuple ys right)).stop ∧
    (layout (.tuple xs left)).storage.size = (layout (.tuple ys right)).storage.size := by
  obtain ⟨_, _, l⟩ := layouts_flatten xs []
  obtain ⟨_, _, r⟩ := layouts_flatten ys []
  constructor
  · funext p
    have hl : (layouts (leaves xs [])).stop p = (layouts xs).stop p := l.correct.stop p
    have hr : (layouts (leaves ys [])).stop p = (layouts ys).stop p := r.correct.stop p
    rw [same] at hl
    exact hl.symm.trans hr
  · have hl := l.storage_size left []
    rw [same] at hl
    exact hl.trans (r.storage_size right []).symm

end Omegyu.Std.Packing.Fields
