import Omegyu.Logic.Box.Layer

/-!
# Repeated layers

A family exposes the recursive positions of a field and the residual
label at one node. Repetition flattens those positions in order while
retaining the grouping in a list of labels. Labels may themselves
describe any number of children.
-/

namespace Omegyu.Box

variable {X A N : Type}

/-- One sort in the disjoint union of nodes. The rank counts the
original value, without the extra constructor of the disjoint union. -/
structure SortIn (X A : Type) (rank : X → Nat → Prop) [SizeOf A] where
  inject : A → X
  select : X → Option A
  exact : ∀ x a, select x = some a ↔ x = inject a
  measure : ∀ a n, rank (inject a) n → n = sizeOf a

theorem SortIn.left {rank : X → Nat → Prop} [SizeOf A] (s : SortIn X A rank) (a : A) :
    s.select (s.inject a) = some a := (s.exact _ _).mpr rfl

/-- A field can itself be a recursive position. Strict descent is
required at the enclosing constructor, after combining its fields. -/
structure Family (X A N : Type) (rank : X → Nat → Prop) [SizeOf A] where
  project : A → Layer N X
  read : Array X → N → Option A
  smaller : ∀ a y, y ∈ (project a).children → ∀ n, rank y n → n ≤ sizeOf a
  inverse : ∀ a, (project a).Post (fun vs n => read vs n = some a)

namespace Family

variable {rank : X → Nat → Prop} [SizeOf A]

def one (s : SortIn X A rank) : Family X A U256 rank where
  project a := Layer.one (s.inject a)
  read ns i := ns[i.toNat]?.bind s.select
  smaller := by
    intro a y h
    simp only [Layer.one, List.mem_singleton] at h
    subst y
    exact fun n hn => Nat.le_of_eq (s.measure a n hn)
  inverse := by
    intro a before after bound
    simp only [Layer.one, List.length_cons, List.length_nil] at bound
    simp [Layer.one, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show before.size < 2 ^ 256 by omega),
      Array.getElem?_append, s.left]

theorem read_one {s : SortIn X A rank} (xs : Array X) (i : U256) (a : A) :
    (one s).read xs i = some a ↔ xs[i.toNat]? = some (s.inject a) := by
  simp only [one]
  cases xs[i.toNat]? <;> simp [s.exact]

theorem select_all (s : SortIn X A rank) (as : List A) :
    (as.map s.inject).mapM s.select = some as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [List.mapM_cons, s.left, ih]

def group (s : SortIn X A rank) : Family X (List A) (U256 × U256) rank where
  project as := Layer.many (as.map s.inject)
  read vs n := (readMany vs n).bind fun xs => xs.mapM s.select
  smaller := by
    intro xs y h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    intro n hn
    rw [s.measure a n hn]
    exact Nat.le_of_lt (List.sizeOf_lt_of_mem ha)
  inverse := by
    intro xs before after bound
    erw [readMany_block before (xs.map s.inject) after bound]
    exact select_all s xs

theorem read_group {s : SortIn X A rank} (xs : Array X) (span : U256 × U256) (as : List A) :
    (group s).read xs span = some as ↔ readMany xs span = some (as.map s.inject) := by
  simp only [group]
  cases readMany xs span with
  | none => simp
  | some ys =>
    simp only [Option.bind_some, Option.some.injEq]
    constructor
    · induction ys generalizing as with
      | nil => cases as <;> simp
      | cons y ys ih =>
        rw [List.mapM_cons]
        cases h : s.select y with
        | none => simp
        | some a =>
          cases h' : ys.mapM s.select with
          | none => simp
          | some vs =>
            simp
            intro eq
            rw [← eq, List.map_cons, (s.exact y a).mp h, ih vs h']
    · rintro rfl
      exact select_all s as

/-- Array and list inputs have identical labels and ordering. -/
def array (f : Family X (List A) N rank) : Family X (Array A) N rank where
  project xs := f.project xs.toList
  read vs n := (f.read vs n).map List.toArray
  smaller xs y h := by
    intro n hn
    have d := f.smaller xs.toList y h n hn
    cases xs
    simp_all
    omega
  inverse xs := by
    intro before after bound
    rw [f.inverse xs.toList before after bound]
    simp

variable (f : Family X A N rank)

theorem traverse_smaller (xs : List A) (y : X)
    (h : y ∈ (Layer.traverse f.project xs).children) (n : Nat) (hn : rank y n) : n ≤ sizeOf xs := by
  induction xs with
  | nil => simp [Layer.traverse, Layer.pure] at h
  | cons a xs ih =>
    simp only [Layer.traverse, Layer.ap, Layer.pure, List.nil_append, List.mem_append] at h
    simp only [List.cons.sizeOf_spec]
    rcases h with h | h
    · have := f.smaller a y h n hn
      omega
    · have := ih h
      omega

theorem traverse_inverse (xs : List A) :
    (Layer.traverse f.project xs).Post
      (fun vs ns => ns.mapM (f.read vs) = some xs) := by
  induction xs with
  | nil =>
    apply Layer.post_pure
    intro
    rfl
  | cons a xs ih =>
    rw [Layer.traverse]
    refine Layer.post_ap ih ?_
    refine Layer.post_ap (f.inverse a) ?_
    apply Layer.post_pure
    intro vs n hn ns hns
    simp [List.mapM_cons, hn, hns]

def list : Family X (List A) (List N) rank where
  project := Layer.traverse f.project
  read vs ns := ns.mapM (f.read vs)
  smaller := f.traverse_smaller
  inverse := f.traverse_inverse

end Family
end Omegyu.Box
