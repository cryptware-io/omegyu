import Omegyu.Lang.Derived
import Omegyu.Lang.Semantics

/-!
# Where storage is kept

A contract's code names its storage by roots.  A layout says where each
root is kept: the slot its value starts at, or the slot a mapping hashes its
keys with.  A layout is a value with evidence: its roots reserve slots that
fit in the slot space, do not overlap, and no two of them share a region and a name.  A layout that
overlaps cannot be constructed.

Layouts default to one ERC-7201 namespace per root. Contiguous placement
and explicit slots are available by choice. Layouts are composed
(`append`, `after`, `shift`); every way gives the same type with the same
evidence.  `Omegyu/Logic/Layout.lean` proves what the evidence is for:
distinct words of storage are kept at distinct slots.
-/

namespace Omegyu

/-- A root at an explicit slot of the indicated region. -/
abbrev AtSlot (_slot : Nat) (α : Type) (_region : Region := .persistent) := α

/-- A root at the ERC-7201 slot of a UTF-8 namespace in the indicated region. -/
abbrev AtNamespace (_name : String) (α : Type) (_region : Region := .persistent) := α

/-- Use automatic placement in transient storage. -/
def Transient (α : Type) := α

mutual
/-- The slots a structure takes where it is placed: those of its value, the
one a mapping hashes its keys with, those of the two structures of a
product, one after the other, the one a list keeps its count in and
hashes for the slot of its elements, or a sum's tag and then the slots of
each alternative in order, which never share a slot. -/
def Shape.span : Shape → Nat
  | gap n => n
  | value τ => τ.size
  | map _ _ => 1
  | prod a b => a.span + b.span
  | list _ => 1
  | sum alts => 1 + Shape.spans alts

/-- The slots some structures take one after the other. -/
def Shape.spans : List Shape → Nat
  | [] => 0
  | a :: as => a.span + Shape.spans as
end

/-- A root of storage as a contract declares it. -/
structure FieldDecl where
  name : String
  region : Region
  shape : Shape
  deriving DecidableEq, Repr, Inhabited

namespace FieldDecl

/-- Two roots that code cannot confuse: they differ in region or in name. -/
def Distinct (a b : FieldDecl) : Prop := a.region ≠ b.region ∨ a.name ≠ b.name

instance : DecidableRel Distinct := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

end FieldDecl

/-- The declaration of a root given as a value. -/
def Root.decl (r : Root shape) : FieldDecl := ⟨r.name, r.region, shape⟩

/-- Source description of a root, including declared but unused roots. -/
structure RootInfo where
  decl : FieldDecl
  info : StorageInfo decl.shape

def Root.description (r : Root shape) : RootInfo := ⟨r.decl, r.info⟩

/-- A root and the slot it is kept from. -/
structure Placed where
  decl : FieldDecl
  base : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Placed

/-- The slot after the last one the root reserves. -/
def stop (p : Placed) : Nat := p.base + p.decl.shape.span

/-- Two reservations that do not overlap: they are in different regions, or
one ends before the other starts, or one reserves nothing. -/
def Apart (a b : Placed) : Prop :=
  a.decl.region ≠ b.decl.region ∨ a.stop ≤ b.base ∨ b.stop ≤ a.base ∨
    a.decl.shape.span = 0 ∨ b.decl.shape.span = 0

instance : DecidableRel Apart := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem Apart.symm {a b : Placed} (h : a.Apart b) : b.Apart a := by
  rcases h with h | h | h | h | h
  · exact .inl (Ne.symm h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inr (.inl h)))

/-- Two placed roots that code cannot confuse. -/
def Distinct (a b : Placed) : Prop := a.decl.Distinct b.decl

instance : DecidableRel Distinct := fun _ _ => inferInstanceAs (Decidable (FieldDecl.Distinct _ _))

/-- The root moved up by a number of slots of its region. -/
def shift (persistent transient : Nat) (p : Placed) : Placed :=
  { p with base := p.base + match p.decl.region with
      | .persistent => persistent
      | .transient => transient }

end Placed

/-- The base is an EVM slot and even the last occupied slot fits.
Check before conversion to a word so no address can wrap. -/
abbrev Layout.Fits (ps : List Placed) : Prop :=
  ∀ p ∈ ps, p.base < 2 ^ 256 ∧ p.stop ≤ 2 ^ 256

/-- ERC-7201. Subtract in a 256-bit word, hash its full big-endian encoding,
then clear the least significant byte. -/
def Layout.namespaceSlot (id : String) : Nat :=
  let first := U256.ofBytes (Keccak.hash id.toUTF8)
  let second := U256.ofBytes (Keccak.hash (U256.toBytes (first - 1)))
  second.toNat / 256 * 256

/-- Where the roots of a contract are kept, with the evidence that no two
overlap and no two are confused. -/
structure Layout where
  placed : List Placed
  fits : Layout.Fits placed := by derived decide +kernel
  apart : placed.Pairwise Placed.Apart := by derived decide +kernel
  named : placed.Pairwise Placed.Distinct := by derived decide
  descriptions : List RootInfo := []

namespace Layout

/-- Validate a computed layout, retaining the same evidence as a literal. -/
def checked (ps : List Placed) : Option Layout :=
  if h : Fits ps ∧ ps.Pairwise Placed.Apart ∧ ps.Pairwise Placed.Distinct then
    some ⟨ps, h.1, h.2.1, h.2.2, []⟩
  else none

/-- The roots a layout places. -/
def decls (l : Layout) : List FieldDecl := l.placed.map (·.decl)

/-- The slot a root is kept from. -/
def base? (l : Layout) (root : FieldDecl) : Option Nat :=
  (l.placed.find? (·.decl = root)).map (·.base)

/-- A slot beyond every slot of a region the layout reserves. -/
def extent (l : Layout) (region : Region) : Nat :=
  (l.placed.map fun p => if p.decl.region = region then p.stop else 0).foldr max 0

/-- The layout without roots. -/
def empty : Layout := { placed := [], fits := by simp [Fits], apart := .nil, named := .nil }

/-! ## Explicit contiguous placement -/

/-- Places roots in order, each region from its next free slot. -/
def place (persistent transient : Nat) : List FieldDecl → List Placed
  | [] => []
  | f :: fs =>
    match f.region with
    | .persistent => ⟨f, persistent⟩ :: place (persistent + f.shape.span) transient fs
    | .transient => ⟨f, transient⟩ :: place persistent (transient + f.shape.span) fs

theorem place_decls (p t : Nat) (fs : List FieldDecl) : (place p t fs).map (·.decl) = fs := by
  induction fs generalizing p t with
  | nil => rfl
  | cons f fs ih =>
    unfold place
    split <;> simp [ih]

/-- Roots are placed at or after the next free slot of their region. -/
theorem place_lower (p t : Nat) (fs : List FieldDecl) :
    ∀ q ∈ place p t fs,
      (q.decl.region = .persistent → p ≤ q.base) ∧ (q.decl.region = .transient → t ≤ q.base) := by
  induction fs generalizing p t with
  | nil => simp [place]
  | cons f fs ih =>
    intro q mem
    unfold place at mem
    split at mem
    · next region =>
      rcases List.mem_cons.mp mem with rfl | rest
      · simp [region]
      · have := ih _ _ q rest
        exact ⟨fun h => Nat.le_trans (Nat.le_add_right _ _) (this.1 h), this.2⟩
    · next region =>
      rcases List.mem_cons.mp mem with rfl | rest
      · simp [region]
      · have := ih _ _ q rest
        exact ⟨this.1, fun h => Nat.le_trans (Nat.le_add_right _ _) (this.2 h)⟩

/-- Roots placed in order do not overlap. -/
theorem place_apart (p t : Nat) (fs : List FieldDecl) : (place p t fs).Pairwise Placed.Apart := by
  induction fs generalizing p t with
  | nil => exact .nil
  | cons f fs ih =>
    unfold place
    split
    · next region =>
      refine List.Pairwise.cons (fun q mem => ?_) (ih _ _)
      by_cases same : q.decl.region = .persistent
      · exact .inr (.inl ((place_lower _ _ fs q mem).1 same))
      · exact .inl (by simpa [region] using Ne.symm same)
    · next region =>
      refine List.Pairwise.cons (fun q mem => ?_) (ih _ _)
      by_cases same : q.decl.region = .transient
      · exact .inr (.inl ((place_lower _ _ fs q mem).2 same))
      · exact .inl (by simpa [region] using Ne.symm same)

/-- Place each region in order from its own base slot. -/
def sequential (fields : List FieldDecl)
    (named : fields.Pairwise FieldDecl.Distinct := by derived decide)
    (persistent transient : Nat := 0)
    (fits : Fits (place persistent transient fields) := by derived decide +kernel) : Layout where
  placed := place persistent transient fields
  fits
  apart := place_apart persistent transient fields
  named := by
    have h : ((place persistent transient fields).map (·.decl)).Pairwise FieldDecl.Distinct := by
      rw [place_decls]
      exact named
    exact (List.pairwise_map (f := Placed.decl)).mp h

@[simp] theorem decls_sequential (fields : List FieldDecl)
    (named : fields.Pairwise FieldDecl.Distinct) (p t : Nat) (fits : Fits (place p t fields)) :
    (sequential fields named p t fits).decls = fields :=
  place_decls p t fields

/-! ## Independent namespaces -/

/-- Each component is placed by identity alone, in its own region.
The occupied ranges still need disjointness and bounds evidence. -/
def namespaceRoots (roots : List FieldDecl) : List Placed :=
  roots.map fun f => ⟨f, namespaceSlot f.name⟩

/-- Apply each requested slot to its own region and root. Conflicting
requests are rejected by the final evidence, even when one came from
the constructor and the other from a method. -/
def requested (roots : List FieldDecl) (pins : List Placed) : List Placed :=
  roots.map fun r =>
    ⟨r, match pins.find? (·.decl = r) with
      | some p => p.base
      | none => namespaceSlot r.name⟩

/-- The layout places every root of the list. -/
abbrev Places (layout : Layout) (roots : List FieldDecl) : Prop :=
  ∀ root ∈ roots, root ∈ layout.decls

/-- The layout keeps every root that is declared at a slot from that slot. -/
abbrev Honors (layout : Layout) (pins : List Placed) : Prop :=
  ∀ p ∈ pins, layout.base? p.decl = some p.base

/-- No root of one list overlaps a root of the other. -/
abbrev ApartFrom (as bs : List Placed) : Prop :=
  ∀ a ∈ as, ∀ b ∈ bs, a.Apart b

/-- No root of one list can be confused with a root of the other. -/
abbrev DistinctFrom (as bs : List Placed) : Prop :=
  ∀ a ∈ as, ∀ b ∈ bs, a.Distinct b

/-! ## What is wrong with a placement

A default proof that finds one of the conditions above false reports what
these functions say, in place of the proposition it decided. Each returns
nothing when it finds no fault. -/

/-- A slot as an author reads it: a hashed one in hexadecimal. -/
def slotName (n : Nat) : String :=
  if n < 2 ^ 32 then toString n else "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The slots a placed root takes, in words. -/
def rangeName (p : Placed) : String :=
  if p.decl.shape.span ≤ 1 then s!"slot {slotName p.base}"
  else s!"slots {slotName p.base} to {slotName (p.stop - 1)}"

/-- Two roots that code would confuse. -/
def confused (a b : FieldDecl) : String :=
  if a = b then s!"The storage root `{a.name}` is listed twice. List it once."
  else
    s!"Two storage roots of this contract are named `{a.name}` and hold different data, so \
      the code of one would read the other's. Give each root its own name."

/-- Two roots that overlap. -/
def overlapping (a b : Placed) : String :=
  s!"The storage roots `{a.decl.name}` and `{b.decl.name}` overlap: `{a.decl.name}` takes \
    {rangeName a} and `{b.decl.name}` takes {rangeName b}. Place them apart."

/-- A root that a layout keeps somewhere else than it is declared. -/
def moved (p : Placed) (kept : Option Nat) : String :=
  match kept with
  | some base =>
    s!"The storage root `{p.decl.name}` is declared at slot {slotName p.base}, but the layout \
      keeps it at slot {slotName base}. Declare it where the layout keeps it."
  | none =>
    s!"The storage root `{p.decl.name}` is declared at slot {slotName p.base}, but the layout \
      does not place it. Add the root to the layout."

@[explains FieldDecl.Distinct] def _root_.Omegyu.FieldDecl.Distinct.problem
    (roots : List FieldDecl) : String :=
  match Derived.firstPair (fun a b => !decide (a.Distinct b)) roots with
  | some (a, b) => confused a b
  | none => ""

@[explains Placed.Distinct] def _root_.Omegyu.Placed.Distinct.problem
    (ps : List Placed) : String :=
  match Derived.firstPair (fun a b => !decide (a.Distinct b)) ps with
  | some (a, b) => confused a.decl b.decl
  | none => ""

@[explains Placed.Apart] def _root_.Omegyu.Placed.Apart.problem (ps : List Placed) : String :=
  match Derived.firstPair (fun a b => !decide (a.Apart b)) ps with
  | some (a, b) => overlapping a b
  | none => ""

@[explains Layout.Fits] def Fits.problem (ps : List Placed) : String :=
  match ps.find? fun p => !(decide (p.base < 2 ^ 256) && decide (p.stop ≤ 2 ^ 256)) with
  | some p => s!"The storage root `{p.decl.name}` reaches past the last slot. Place it lower."
  | none => ""

@[explains Layout.Places] def Places.problem (layout : Layout) (roots : List FieldDecl) : String :=
  match roots.find? (· ∉ layout.decls) with
  | some root =>
    if layout.decls.any fun d => d.name == root.name && d.region == root.region then
      s!"The layout keeps other data under the name `{root.name}` than the code of this \
        contract uses there. Give the root that the code uses its own name."
    else
      s!"The layout does not place `{root.name}`, which the code of this contract uses. Add \
        the root to the layout. A layout passed as `.extend layout` in place of `.use layout` \
        has the remaining roots placed for it."
  | none => ""

@[explains Layout.Honors] def Honors.problem (layout : Layout) (pins : List Placed) : String :=
  match pins.find? fun p => layout.base? p.decl != some p.base with
  | some p => moved p (layout.base? p.decl)
  | none => ""

@[explains Layout.ApartFrom] def ApartFrom.problem (as bs : List Placed) : String :=
  match Derived.firstAcross (fun a b => !decide (a.Apart b)) as bs with
  | some (a, b) => overlapping a b
  | none => ""

@[explains Layout.DistinctFrom] def DistinctFrom.problem (as bs : List Placed) : String :=
  match Derived.firstAcross (fun a b => !decide (a.Distinct b)) as bs with
  | some (a, _) =>
    s!"Both layouts keep a storage root named `{a.decl.name}`. Give each root its own name."
  | none => ""

/-- Closed layouts use kernel reduction. Some layouts have an open
handler parameter which disappears when gathering storage references. -/
macro "placement_proof" : tactic =>
  `(tactic| derived check_choices first | decide +kernel | exact of_decide_eq_true rfl)

/-- Automatic placement of roots not supplied by a component layout. -/
def inferred (roots : List FieldDecl) (pins : List Placed)
    (named : roots.Pairwise FieldDecl.Distinct := by placement_proof)
    (fits : Fits (requested roots pins) := by placement_proof)
    (apart : (requested roots pins).Pairwise Placed.Apart := by placement_proof) : Layout :=
  { placed := requested roots pins, fits, apart, named := List.pairwise_map.mpr named }

/-- A layout covers every used root and honors every explicit placement.
The same evidence is required when the contract supplies a custom layout. -/
structure For (roots : List FieldDecl) (pins : List Placed := []) where
  layout : Layout
  placed : layout.Places roots
  pinned : layout.Honors pins

def For.use {roots : List FieldDecl} {pins : List Placed} (layout : Layout)
    (placed : layout.Places roots := by placement_proof)
    (pinned : layout.Honors pins := by placement_proof) :
    For roots pins :=
  ⟨layout, placed, pinned⟩

/-- Discharge the obligations on one list of slots in one kernel reduction.
Each computed namespace can then be shared by the range and pairwise checks. -/
abbrev Placement (roots : List FieldDecl) (pins ps : List Placed) : Prop :=
  roots.Pairwise FieldDecl.Distinct ∧ Fits ps ∧ ps.Pairwise Placed.Apart ∧
    ∀ p ∈ pins, (ps.find? (·.decl = p.decl)).map (·.base) = some p.base

/-- Where a list of placed roots keeps a root. -/
private def keeps (ps : List Placed) (root : FieldDecl) : Option Nat :=
  (ps.find? (·.decl = root)).map (·.base)

@[explains Layout.Placement]
def Placement.problem (roots : List FieldDecl) (pins ps : List Placed) : String :=
  let named := FieldDecl.Distinct.problem roots
  if named != "" then named else
  match pins.find? fun p => keeps ps p.decl != some p.base with
  | some p =>
    s!"The storage root `{p.decl.name}` is declared at slot {slotName p.base} and at another \
      slot. Declare it at one."
  | none =>
  let apart := Placed.Apart.problem ps
  if apart != "" then apart else Fits.problem ps

def For.inferred (roots : List FieldDecl) (pins : List Placed)
    (ok : Placement roots pins (requested roots pins) := by placement_proof) : For roots pins :=
  ⟨Layout.inferred roots pins ok.1 ok.2.1 ok.2.2.1,
    fun _ mem => by simpa [Layout.inferred, decls, requested, List.map_map, Function.comp_def]
      using mem, ok.2.2.2⟩

def For.sequential (roots : List FieldDecl)
    (named : roots.Pairwise FieldDecl.Distinct := by derived decide)
    (fits : Layout.Fits (Layout.place 0 0 roots) := by derived decide +kernel) : For roots :=
  ⟨Layout.sequential roots named 0 0 fits, fun root mem => by
    rw [Layout.decls_sequential]; exact mem, by simp [Honors]⟩

/-- Automatic placement has the same validity obligations as a manual layout. -/
def For.namespaced (roots : List FieldDecl)
    (named : roots.Pairwise FieldDecl.Distinct := by derived decide)
    (fits : Fits (namespaceRoots roots) := by derived decide +kernel)
    (apart : (namespaceRoots roots).Pairwise Placed.Apart := by derived decide +kernel) :
    For roots :=
  ⟨{ placed := namespaceRoots roots, fits, apart, named := List.pairwise_map.mpr named },
    fun _ mem => by simpa [decls, namespaceRoots, List.map_map, Function.comp_def] using mem,
    by simp [Honors]⟩

/-! ## Composition -/

/-- Two layouts side by side, given that the roots of one are apart and
distinct from those of the other. -/
def append (a b : Layout)
    (apart : ApartFrom a.placed b.placed := by derived decide +kernel)
    (named : DistinctFrom a.placed b.placed := by derived decide) : Layout where
  placed := a.placed ++ b.placed
  descriptions := a.descriptions ++ b.descriptions
  fits := by
    intro p mem
    exact (List.mem_append.mp mem).elim (a.fits p) (b.fits p)
  apart := List.pairwise_append.mpr ⟨a.apart, b.apart, apart⟩
  named := List.pairwise_append.mpr ⟨a.named, b.named, named⟩

/-- Keep the original component intact and place the remaining roots.
The component may already provide some of the requested placements. -/
structure Extension (base : Layout) (roots : List FieldDecl) (pins : List Placed) where
  extra : For (roots.filter (· ∉ base.decls)) (pins.filter (·.decl ∉ base.decls)) := by
    derived exact Omegyu.Layout.For.inferred _ _
  apart : ApartFrom base.placed extra.layout.placed := by placement_proof
  distinct : DistinctFrom base.placed extra.layout.placed := by placement_proof
  pinned : (base.append extra.layout apart distinct).Honors pins := by placement_proof

/-- Collect the internal checks on the new roots and their obligations
against the component's existing slots. -/
abbrev Extension.Valid (base : Layout) (roots : List FieldDecl) (pins : List Placed) : Prop :=
  let rs := roots.filter (· ∉ base.decls)
  let ps := pins.filter (·.decl ∉ base.decls)
  let extra := requested rs ps
  Placement rs ps extra ∧
    (∀ a ∈ base.placed, ∀ b ∈ extra, a.Apart b) ∧
    (∀ a ∈ base.placed, ∀ b ∈ extra, a.Distinct b) ∧
    ∀ p ∈ pins, ((base.placed ++ extra).find? (·.decl = p.decl)).map (·.base) = some p.base

@[explains Layout.Extension.Valid]
def Extension.Valid.problem (base : Layout) (roots : List FieldDecl) (pins : List Placed) :
    String :=
  let rs := roots.filter (· ∉ base.decls)
  let ps := pins.filter (·.decl ∉ base.decls)
  let extra := requested rs ps
  let own := Placement.problem rs ps extra
  if own != "" then own else
  match Derived.firstAcross (fun a b => !decide (a.Distinct b)) base.placed extra with
  | some (a, _) =>
    s!"The layout keeps other data under the name `{a.decl.name}` than the code of this \
      contract uses there. Give the root that the code uses its own name."
  | none =>
  let apart := ApartFrom.problem base.placed extra
  if apart != "" then apart else
  match pins.find? fun p => keeps (base.placed ++ extra) p.decl != some p.base with
  | some p => moved p (keeps (base.placed ++ extra) p.decl)
  | none => ""

def Extension.inferred (base : Layout) (roots : List FieldDecl) (pins : List Placed)
    (ok : Extension.Valid base roots pins := by placement_proof) : Extension base roots pins :=
  ⟨For.inferred _ _ ok.1, ok.2.1, ok.2.2.1, ok.2.2.2⟩

/-- Retain unused declarations and descriptions when extending a layout. -/
def For.extend {roots : List FieldDecl} {pins : List Placed} (base : Layout)
    (e : Extension base roots pins := by derived exact Omegyu.Layout.Extension.inferred _ _ _) :
    For roots pins :=
  ⟨base.append e.extra.layout e.apart e.distinct, fun r h => by
    simp only [decls, append, List.map_append, List.mem_append]
    by_cases mem : r ∈ base.decls
    · exact Or.inl mem
    · exact Or.inr (e.extra.placed r (by simp [h, mem])), e.pinned⟩

theorem shift_apart {persistent transient : Nat} {a b : Placed} (h : a.Apart b) :
    (a.shift persistent transient).Apart (b.shift persistent transient) := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · by_cases same : a.decl.region = b.decl.region
    · refine .inr (.inl ?_)
      simp only [Placed.shift, Placed.stop, same] at h ⊢
      omega
    · exact .inl same
  · by_cases same : a.decl.region = b.decl.region
    · refine .inr (.inr (.inl ?_))
      simp only [Placed.shift, Placed.stop, same] at h ⊢
      omega
    · exact .inl same
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-- The layout moved up, each region by a number of slots.  Moving keeps
roots apart, so a part's layout can be reused wherever there is room. -/
def shift (l : Layout) (persistent transient : Nat)
    (fits : Fits (l.placed.map (Placed.shift persistent transient)) := by derived decide +kernel) :
    Layout where
  fits
  placed := l.placed.map (Placed.shift persistent transient)
  descriptions := l.descriptions
  apart := List.pairwise_map.mpr (l.apart.imp shift_apart)
  named := List.pairwise_map.mpr (l.named.imp id)

theorem stop_le_extent (l : Layout) {p : Placed} (mem : p ∈ l.placed) :
    p.stop ≤ l.extent p.decl.region := by
  have bound : ∀ (ps : List Placed), p ∈ ps →
      p.stop ≤ (ps.map fun q => if q.decl.region = p.decl.region then q.stop else 0).foldr max 0 := by
    intro ps
    induction ps with
    | nil => intro mem; cases mem
    | cons q qs ih =>
      intro mem
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp mem with rfl | rest
      · simp only [ite_true]
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih rest) (Nat.le_max_right _ _)
  exact bound l.placed mem

/-- The second layout placed after the first: moved beyond every slot the
first reserves, so the two cannot overlap whatever they are.  It needs only
that their roots are distinct. -/
def after (a b : Layout)
    (named : DistinctFrom a.placed b.placed := by derived decide)
    (fits : Fits (b.placed.map (Placed.shift (a.extent .persistent) (a.extent .transient))) :=
      by derived decide +kernel) : Layout :=
  a.append (b.shift (a.extent .persistent) (a.extent .transient) fits)
    (by
      intro p pmem q qmem
      obtain ⟨q', qmem', rfl⟩ := List.mem_map.mp qmem
      by_cases same : p.decl.region = q'.decl.region
      · refine .inr (.inl ?_)
        have bound := a.stop_le_extent pmem
        cases region : q'.decl.region <;>
          simp only [Placed.shift, region, same] at bound ⊢ <;> omega
      · exact .inl same)
    (by
      intro p pmem q qmem
      obtain ⟨q', qmem', rfl⟩ := List.mem_map.mp qmem
      exact named p pmem q' qmem')

end Layout
end Omegyu
