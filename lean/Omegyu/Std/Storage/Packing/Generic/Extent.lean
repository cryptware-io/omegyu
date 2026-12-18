import Omegyu.Std.Storage.Packing.Generic.Law

/-!
# From relative bit positions to the emitted storage span

Count all the words of the resulting shape, including gaps and independent
roots. A dedicated representation can be smaller than the inline budget.
-/

namespace Omegyu.Std.Packing.Generic

open Omegyu.Std.Packing.Reservation

variable {P Q : Shape → Type 1} {α : Type} {s S} [Storable α s S]

variable {base n : Nat} {a : Append P} {g : Pending P} {b : Builder P}

/-- An arbitrary suffix can start at or before the given base. -/
def Append.Bounded (a : Append P) (base : Nat) : Prop :=
  ∀ t info, (a t info).shape.span ≤ base + t.span

theorem Record.bounded {r : Record P} (h : r.shape.span ≤ base) :
    r.append.Bounded base :=
  fun _ _ => Nat.add_le_add_right h _

private theorem Append.Bounded.skip (h : a.Bounded base) (n : Nat) :
    (a.skip n).Bounded (base + n) := by
  unfold Append.skip
  split
  · subst n; exact h
  · exact Record.bounded (h (.gap n) .raw)

/-- A fresh group can append any suffix and a shared group can fill
any compatible block, both within the same prefix budget. -/
structure Pending.Bounded (g : Pending P) (base : Nat) : Prop where
  fresh : g.ranges.isEmpty = true → g.append.Bounded base
  share : ∀ block prefix_ info, (g.share block prefix_ info).shape.span ≤ base + block.count

theorem Append.Bounded.empty (h : a.Bounded base) :
    (Generic.empty a).Bounded base := by
  refine ⟨fun _ => h, fun block _ info => ?_⟩
  have le := h (.value block.block.ty) info
  rw [Shape.span, block.block.size] at le
  exact le

/-- Dedicated fields also respect the inline word budget. -/
structure Builder.Bounded (b : Builder P) (base : Nat) : Prop where
  pending : b.pending.Bounded base
  direct : b.dedicated = true → b.direct.shape.span ≤ base + slots b.pending.stop

private theorem Builder.Bounded.checked (h : b.Bounded base) {r : Record P}
    (ok : b.checked = some r) : r.shape.span ≤ base + slots b.pending.stop := by
  unfold Builder.checked at ok
  split at ok
  · cases ok; exact h.direct ‹_›
  · unfold Pending.packed? at ok
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok
    · cases ok; exact h.pending.share _ _ _
    · cases ok

theorem span_of_beq {x y : Shape} (h : x.beq y = true) : x.span = y.span := by
  have eq : x = y := by
    apply of_decide_eq_true
    unfold Shape.instDecidableEq
    rw [dite_eq_left h]
    rfl
  rw [eq]

private theorem inline_size {t : Ty} (side : Image.empty (layout t).side = true) :
    (layout t).storage.size = slots ((layout t).stop 0) := by
  rw [Format.storage, (layout t).image.size, (layout t).block.size,
    (Image.empty_unique _ side).1, Nat.add_zero]

theorem Pending.Bounded.shared (h : g.Bounded base)
    (H : (Ty → Type) → Type) (k : Binding α (select S H (codec α)))
    (side : Image.empty (layout k.ty).side = true) (name : String) (p : Nat) :
    ((Column.shared H k side).attach g name p).Bounded base := by
  rw [Column.attach]
  dsimp only
  split
  · next single =>
    refine ⟨⟨(fun bad => nomatch bad), fun block prefix_ info => ?_⟩, fun _ => ?_⟩
    · exact h.share _ _ _
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at single
      obtain ⟨⟨⟨fresh, rfl⟩, eq⟩, le⟩ := single
      refine Nat.le_trans (h.fresh fresh (.value k.ty) _) (Nat.add_le_add_left ?_ _)
      rw [← span_of_beq eq]
      rw [inline_size side] at le
      exact le
  · refine ⟨⟨(fun bad => nomatch bad), fun block prefix_ info => ?_⟩, ?_⟩
    · exact h.share _ _ _
    · intro single
      change (g.ranges.isEmpty && p == 0 && _ &&
        decide (s.span ≤ (layout k.ty).storage.size)) = true at single
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at single
      obtain ⟨⟨⟨fresh, rfl⟩, _⟩, le⟩ := single
      rw [inline_size side] at le
      exact Nat.le_trans (h.fresh fresh s _) (Nat.add_le_add_left le _)

private def Builder.Within (b : Builder P) (base n : Nat) : Prop :=
  b.Bounded base ∧ base * 256 + b.pending.stop ≤ n * 256

private theorem Pending.Bounded.attach (h : g.Bounded base) (c : Column α)
    (name : String) (p : Nat) (lo : base * 256 ≤ p)
    (fresh : p % 256 = 0 → g.ranges.isEmpty = true ∧ p = base * 256)
    (aligned : p % 256 + c.space.first.val ≤ 256) (fits : c.space.Fits p (n * 256)) :
    let next := c.attach g name (p - base * 256)
    next.Within (if next.pending.ranges.isEmpty then slots (c.space.stop p) else base) n := by
  cases c with
  | separate t info field =>
    dsimp only
    rw [ite_eq_left (by rfl)]
    change p % 256 + 256 ≤ 256 at aligned
    obtain ⟨clear, rfl⟩ := fresh (by omega)
    change base * 256 + t.span * 256 ≤ n * 256 at fits
    have eq : slots (base * 256 + t.span * 256) = base + t.span := by unfold slots; omega
    have le := h.fresh clear t (.field name info)
    refine ⟨⟨Append.Bounded.empty (Record.bounded ?_), fun _ => ?_⟩, ?_⟩
    · change (g.append t _).shape.span ≤ slots (base * 256 + t.span * 256)
      rwa [eq]
    · change (g.append t (.field name info)).shape.span ≤ slots (base * 256 + t.span * 256) + slots 0
      rwa [eq, show slots 0 = 0 from rfl, Nat.add_zero]
    · change slots (base * 256 + t.span * 256) * 256 + 0 ≤ n * 256
      rwa [eq, Nat.add_zero, Nat.add_mul]
  | shared H k side =>
    dsimp only
    have span :
        ((Column.shared H k side).attach g name (p - base * 256)).pending.stop =
          (layout k.ty).stop (p - base * 256) := by
      rw [Column.attach]; dsimp only; split <;> rfl
    rw [ite_eq_right (by rw [Column.attach]; dsimp only; split <;> exact Bool.false_ne_true)]
    refine ⟨h.shared H k side name _, ?_⟩
    rw [span]
    have hi := (Column.shared H k side).space.tight
    rw [Nat.add_comm, ← (layout_tight k.ty).shift, Nat.sub_add_cancel lo]
    exact (hi _ _).mp fits

/-- An absolute budget for each positioned field. The field may choose
any layout from its capacity relation. -/
def Row.Fits : {P : Shape → Type 1} → Row P → Nat → Prop
  | _, .nil, _ => True
  | _, @Row.cons _ _ _ _ _ _ c _ p tail _, n =>
    p % 256 + c.space.first.val ≤ 256 ∧ c.space.Fits p (n * 256) ∧ tail.Fits n

theorem Row.fits_insert (row : Row P) (c : Column α) (name : String) (p n : Nat) :
    (row.insert c name p).Fits n ↔
      p % 256 + c.space.first.val ≤ 256 ∧ c.space.Fits p (n * 256) ∧ row.Fits n := by
  induction row with
  | nil => rfl
  | cons d key q tail join ih =>
    rw [insert]
    split
    · rfl
    · rw [Fits, ih, Fits]
      simp only [and_left_comm, and_assoc, and_comm]

private theorem Row.build_bounded {A : Shape → Type 1} {row : Row P}
    (fits : row.Fits n) {b : Builder A} (h : b.Within base n)
    {r : Record (fun σ => P σ × A σ)} (ok : row.build b base = some r) :
    r.shape.span ≤ n := by
  induction row generalizing A base with
  | nil =>
    rw [build, Option.map_eq_some_iff] at ok
    obtain ⟨_, checked, rfl⟩ := ok
    have le := h.2
    exact Nat.le_trans (h.1.checked checked) (by unfold slots; omega)
  | cons c name p tail join ih =>
    rw [build] at ok
    split at ok
    · cases ok
    obtain ⟨aligned, room, rest⟩ := fits
    simp only [pure_bind, bind_pure_comp, Functor.map] at ok
    split at ok
    · next shared =>
      obtain ⟨_, built, rfl⟩ := Option.map_eq_some_iff.mp ok
      have within := h.1.pending.attach c name p (by omega)
        (by unfold slots at shared; omega) aligned room
      exact ih rest within built
    · next later =>
      have origin (a : Append A) (le : a.Bounded (slots (base * 256 + b.pending.stop))) :
          (empty (a.skip (p / 256 - slots (base * 256 + b.pending.stop)))).Bounded (p / 256) := by
        have skipped := (le.skip (p / 256 - slots (base * 256 + b.pending.stop))).empty
        rwa [Nat.add_sub_of_le (Nat.le_of_not_gt later)] at skipped
      split at ok
      · next fresh =>
        obtain ⟨_, built, rfl⟩ := Option.map_eq_some_iff.mp ok
        have prefix_ := origin b.pending.append fun t info =>
          Nat.le_trans (h.1.pending.fresh fresh t info)
            (Nat.add_le_add_right (by unfold slots; omega) _)
        exact ih rest (prefix_.attach c name p (by omega)
          (fun _ => ⟨rfl, by omega⟩) aligned room) built
      · obtain ⟨prev, checked, ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_, built, rfl⟩ := Option.map_eq_some_iff.mp ok
        have le := h.1.checked checked
        have prefix_ := origin prev.append (Record.bounded (by unfold slots at *; omega))
        exact ih rest (prefix_.attach c name p (by omega)
          (fun _ => ⟨rfl, by omega⟩) aligned room) built

/-- Assembling a row cannot increase its word budget, including the
space between disjoint groups. This also covers a row with no columns. -/
theorem Row.build_le {row : Row P} (fits : row.Fits n)
    {r : Record (fun σ => P σ × PUnit)} (ok : row.build start 0 = some r) :
    r.shape.span ≤ n := by
  have fresh : start.pending.Bounded 0 :=
    Append.Bounded.empty (fun _ _ => Nat.le_add_left _ _)
  exact build_bounded fits ⟨⟨fresh, fun _ => Nat.le_refl _⟩, Nat.zero_le _⟩ ok

namespace Plan

/-- All inserted columns are aligned and accounted for by either the
automatic cursor or a reservation. Quantify over future pins as well. -/
def Valid (b : Plan P) : Prop :=
  b.reserved.Pairwise (fun x y => x.start ≤ y.start) ∧
  ∀ rs : List Interval, rs.Pairwise (fun x y => x.start ≤ y.start) →
    ∀ n, (b.fields rs).1 ≤ n * 256 → (∀ x ∈ b.reserved, x.stop ≤ n * 256) →
      (b.fields rs).2.Fits n

variable {b : Plan P}

theorem Valid.empty : Valid Plan.empty :=
  ⟨.nil, fun _ _ _ _ _ => True.intro⟩

theorem Valid.map (h : b.Valid) (f : ∀ {σ}, P σ → Q σ) : (b.map f).Valid :=
  h

theorem Valid.atom (h : b.Valid) (α : Type) {s S} [Storable α s S] (name : String) :
    (b.atom α name).Valid := by
  refine ⟨h.1, ?_⟩
  intro rs sorted n hi pins
  let c := Column.of α
  let p := (b.fields rs).1
  let a := c.space.available p rs
  change a.stop ≤ n * 256 at hi
  change ((b.fields rs).2.insert c name a.start).Fits n
  obtain ⟨lo, align, fit, _⟩ := c.space.available_legal p sorted
  have ends : c.space.stop a.start ≤ a.stop := (c.space.tight _ _).mp fit
  have bound := Nat.le_trans ends hi
  exact (Row.fits_insert ..).mpr ⟨align, (c.space.tight _ _).mpr bound,
    h.2 rs sorted n (Nat.le_trans lo (Nat.le_trans (c.space.advance _) bound)) pins⟩

theorem Valid.fixed (h : b.Valid) (c : Column α) (name : String) (p : Nat)
    {out : Plan (More P α)} (ok : b.fixed c name p = some out) : out.Valid := by
  unfold Plan.fixed at ok
  dsimp only at ok
  split at ok
  · next good =>
    cases ok
    refine ⟨reserve_sorted _ h.1, ?_⟩
    intro rs sorted n hi pins
    let a : Interval := ⟨p, c.space.stop p⟩
    change ∀ x ∈ reserve a b.reserved, x.stop ≤ n * 256 at pins
    change ((b.fields rs).2.insert c name p).Fits n
    exact (Row.fits_insert ..).mpr ⟨good.1,
      (c.space.tight _ _).mpr (pins a ((mem_reserve ..).mpr (.inl rfl))),
      h.2 rs sorted n hi fun x hx => pins x ((mem_reserve ..).mpr (.inr hx))⟩
  · cases ok

private theorem Valid.component {α t S} (h : b.Valid)
    (name : String) (d : StorageData α t S) (original : d.inlineValue = none) :
    (traversal.component b name d original).Valid := by
  unfold Traversal.component
  letI : Storable α t S := ⟨d⟩
  exact h.atom α name

theorem Valid.extend {α S} (h : b.Valid) (name : String) (c : Components α S) :
    (traversal.extend b name c).Valid := by
  induction c generalizing P name with
  | inline | root => rw [Traversal.extend]; exact h.component _ _ _
  | product _ _ l r =>
    rw [Traversal.extend]
    exact r (l h name) name
  | assemble _ _ _ _ ih | copied _ _ ih => rw [Traversal.extend]; exact ih h name
  | field key _ ih => exact ih h (name ++ "." ++ key)

theorem Valid.add (h : b.Valid) (α : Type) {s S} [Storable α s S] (name : String)
    (anchor : Anchor) {out : Plan (More P α)} (ok : b.add α name anchor = some out) :
    out.Valid := by
  cases anchor with
  | auto =>
    cases ok
    unfold Traversal.add
    dsimp only
    split
    · exact h.extend name _
    · exact h.atom α name
  | slot n => exact h.fixed _ _ _ ok
  | bit p =>
    rw [Plan.add] at ok
    split at ok
    · exact h.fixed _ _ _ ok
    · cases ok

theorem finish_le (h : b.Valid) {r : Record P} (ok : b.finish = some r)
    (cursor : (b.fields b.reserved).1 ≤ n * 256)
    (pins : ∀ x ∈ b.reserved, x.stop ≤ n * 256) :
    r.shape.span ≤ n := by
  have fits := h.2 _ h.1 n cursor pins
  unfold finish at ok
  obtain ⟨_, built, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · cases ok; exact Row.build_le fits built
  · cases ok

/-- A layout specification. Explicit intervals stay at their declared
addresses. The automatic fields may leave arbitrary gaps, even inside
products. No sort order or insertion procedure is imposed on the pins. -/
structure Demand where
  pins : List Interval
  room : List Interval → Nat → Prop

def Demand.empty : Demand := ⟨[], fun _ _ => True⟩

def Demand.fixed (d : Demand) (space : Space) (p : Nat) : Demand :=
  { d with pins := ⟨p, space.stop p⟩ :: d.pins }

def Demand.add (d : Demand) (α : Type) {s S} [Storable α s S] : Anchor → Demand
  | .slot n => d.fixed (.independent s.span) (n * 256)
  | .bit p => d.fixed (Column.of α).space p
  | .auto =>
    let cs := (embedded α).parts
    { d with room := fun rs e => ∃ p, d.room rs p ∧
        if cs.split then Room rs cs p e else Fits rs (Column.of α).space p e }

def Demand.Fits (d : Demand) (n : Nat) : Prop :=
  (∀ x ∈ d.pins, x.stop ≤ n * 256) ∧ d.room d.pins (n * 256)

/-- Allow arbitrary later reservations, in any order in the specification.
A plan realizes the specification precisely at every automatic cursor bound. -/
structure Realizes (b : Plan P) (d : Demand) : Prop where
  valid : b.Valid
  pins : ∀ x, x ∈ b.reserved ↔ x ∈ d.pins
  cursor : ∀ {rs : List Interval}, rs.Pairwise (fun x y => x.start ≤ y.start) →
    ∀ other : List Interval, (∀ x, x ∈ rs ↔ x ∈ other) →
    ∀ e, (b.fields rs).1 ≤ e ↔ d.room other e

variable {d : Demand}

theorem Realizes.empty : Realizes Plan.empty Demand.empty :=
  ⟨Valid.empty, fun _ => Iff.rfl, fun _ _ _ _ => iff_of_true (Nat.zero_le _) trivial⟩

theorem Realizes.map (h : b.Realizes d) (f : ∀ {σ}, P σ → Q σ) :
    (b.map f).Realizes d :=
  ⟨h.valid, h.pins, h.cursor⟩

theorem Realizes.fixed (h : b.Realizes d) (c : Column α) (name : String) (p : Nat)
    {out : Plan (More P α)} (ok : b.fixed c name p = some out) :
    out.Realizes (d.fixed c.space p) := by
  refine ⟨h.valid.fixed c name p ok, ?_, ?_⟩ <;>
    unfold Plan.fixed at ok <;> dsimp only at ok <;> split at ok <;> cases ok
  · intro x
    let a : Interval := ⟨p, c.space.stop p⟩
    change x ∈ reserve a b.reserved ↔ x ∈ a :: d.pins
    rw [mem_reserve, h.pins, List.mem_cons]
  · exact h.cursor

private theorem Fits.congr {rs other : List Interval} (same : ∀ x, x ∈ rs ↔ x ∈ other)
    (space : Space) (p e : Nat) : Fits rs space p e ↔ Fits other space p e := by
  simp only [Fits, Space.Legal, same]

private theorem Room.congr {rs other : List Interval} (same : ∀ x, x ∈ rs ↔ x ∈ other)
    {α S} (cs : Components α S) (p e : Nat) : Room rs cs p e ↔ Room other cs p e := by
  induction cs generalizing p e with
  | inline | root => rw [Room, Room]; exact Fits.congr same _ _ _
  | product _ _ l r => simp only [Room, l, r]
  | assemble _ _ _ _ ih | copied _ _ ih | field _ _ ih => exact ih p e

private theorem extend_reserved {α S} (b : Plan P) (name : String) (cs : Components α S) :
    (traversal.extend b name cs).reserved = b.reserved := by
  induction cs generalizing P name with
  | inline | root => rfl
  | product l r left right =>
    rw [Traversal.extend]
    change (traversal.extend (traversal.extend b name l) name r).reserved = _
    rw [right, left]
  | assemble _ _ _ _ ih | copied _ _ ih => exact ih b name
  | field key _ ih => exact ih b (name ++ "." ++ key)

private theorem Realizes.auto (h : b.Realizes d) (α : Type) {s S} [Storable α s S]
    (name : String) :
    (traversal.add b α name).Realizes (d.add α .auto) := by
  refine ⟨h.valid.add α name .auto rfl, ?_, ?_⟩
  · intro x
    unfold Traversal.add
    dsimp only
    split
    · change x ∈ (traversal.extend b name ((embedded α).parts)).reserved ↔ x ∈ d.pins
      rw [extend_reserved, h.pins]
    · exact h.pins x
  · intro rs sorted other same e
    have before := h.cursor sorted other same
    unfold Traversal.add Demand.add
    dsimp only
    by_cases expand : ((embedded α).parts).split = true
    · rw [ite_eq_left expand]
      simp only [ite_eq_left expand]
      change ((traversal.extend b name ((embedded α).parts)).fields rs).1 ≤ e ↔ _
      rw [extend_le_iff sorted, Room.congr same]
      constructor
      · exact fun fits => ⟨_, (before _).mp (Nat.le_refl _), fits⟩
      · rintro ⟨mid, prefix_, fits⟩
        exact Room.earlier fits ((before mid).mpr prefix_)
    · rw [ite_eq_right expand]
      simp only [ite_eq_right expand]
      change ((b.atom α name).fields rs).1 ≤ e ↔ _
      rw [atom_le_iff sorted, Fits.congr same]
      constructor
      · exact fun fits => ⟨_, (before _).mp (Nat.le_refl _), fits⟩
      · rintro ⟨mid, prefix_, fits⟩
        exact Fits.earlier fits ((before mid).mpr prefix_)

/-- One rule for every mixture of automatic and annotated fields, at
every instantiation of the field's storage type. -/
theorem Realizes.add (h : b.Realizes d) (α : Type) {s S} [Storable α s S] (name : String)
    (anchor : Anchor) {out : Plan (More P α)} (ok : b.add α name anchor = some out) :
    out.Realizes (d.add α anchor) := by
  cases anchor with
  | auto => cases ok; exact h.auto α name
  | slot n => exact h.fixed (Column.direct α) _ _ ok
  | bit p =>
    rw [Plan.add] at ok
    split at ok
    · exact h.fixed (Column.of α) _ _ ok
    · cases ok

/-- The emitted record fits every word budget admitting an ordered
placement of the specified fields around the same explicit intervals.
The premise requires successful assembly, which checks for overlapping pins. -/
theorem Realizes.finish_le (h : b.Realizes d) {r : Record P} (ok : b.finish = some r)
    (room : d.Fits n) : r.shape.span ≤ n :=
  Plan.finish_le h.valid ok ((h.cursor h.valid.1 _ h.pins _).mpr room.2)
    fun x hx => room.1 x ((h.pins x).mp hx)

/-- Composition through the fallible operations used by derived records.
No claim of successful assembly is needed until a record is selected. -/
def Matches (candidate : Option (Plan P)) (d : Demand) : Prop :=
  ∀ b, candidate = some b → b.Realizes d

variable {candidate : Option (Plan P)}

theorem Matches.empty : Matches (some Plan.empty) Demand.empty := by
  rintro _ eq
  cases eq
  exact Realizes.empty

theorem Matches.add (h : Matches candidate d) (α : Type) {s S} [Storable α s S]
    (name : String) (anchor : Anchor) :
    Matches (candidate.bind fun b => b.add α name anchor) (d.add α anchor) := by
  intro out ok
  obtain ⟨b, selected, added⟩ := Option.bind_eq_some_iff.mp ok
  exact (h b selected).add α name anchor added

theorem Matches.verified_le (h : Matches candidate d)
    {ok : Record P → Prop} [DecidablePred ok] {r : {x : Record P // ok x}}
    (selected : verify (candidate.bind Plan.finish) ok = some r) (room : d.Fits n) :
    r.val.shape.span ≤ n := by
  unfold verify at selected
  obtain ⟨_, finished, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨b, found, built⟩ := Option.bind_eq_some_iff.mp finished
  split at selected
  · cases selected; exact (h b found).finish_le built room
  · cases selected

/-- Bit endpoint of the complete reservation table, including holes
before the last pinned field. -/
def extent : List Interval → Nat
  | [] => 0
  | x :: xs => max x.stop (extent xs)

private theorem extent_le {xs : List Interval} {e : Nat}
    (h : ∀ x ∈ xs, x.stop ≤ e) : extent xs ≤ e := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact Nat.max_le.mpr ⟨h _ List.mem_cons_self, ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))⟩

/-- The capacity of a placement before emitting physical groups. This
uses just the cursor and reservations. The comparison applies equally to
a shape assembled ahead of time and to a computed layout. -/
def capacity (b : Plan P) : Nat :=
  slots (max (b.fields b.reserved).1 (extent b.reserved))

theorem Realizes.capacity_le (h : b.Realizes d) (room : d.Fits n) :
    b.capacity ≤ n :=
  (slots_le_iff _ _).mpr (Nat.max_le.mpr
    ⟨(h.cursor h.valid.1 _ h.pins _).mpr room.2,
      extent_le fun x hx => room.1 x ((h.pins x).mp hx)⟩)

/-- A concrete proposal must be backed by an accepted placement and
use no more than its slot budget. -/
def Within (shape : Shape) (candidate : Option (Plan P)) : Prop :=
  match candidate with
  | none => False
  | some b => shape.span ≤ b.capacity

instance {shape : Shape} {plan : Option (Plan P)} : Decidable (Within shape plan) := by
  cases plan <;> unfold Within <;> dsimp only <;> infer_instance

theorem Matches.span_le {shape : Shape} (h : Matches candidate d)
    (ok : Within shape candidate) (room : d.Fits n) : shape.span ≤ n := by
  cases candidate with
  | none => exact False.elim ok
  | some b => exact Nat.le_trans ok ((h b rfl).capacity_le room)

theorem Matches.get_le (h : Matches candidate d)
    {ok : Record P → Prop} [DecidablePred ok]
    (valid : (verify (candidate.bind Plan.finish) ok).isSome = true) (room : d.Fits n) :
    ((verify (candidate.bind Plan.finish) ok).get valid).val.shape.span ≤ n :=
  h.verified_le (Option.some_get valid).symm room

end Plan

end Omegyu.Std.Packing.Generic
