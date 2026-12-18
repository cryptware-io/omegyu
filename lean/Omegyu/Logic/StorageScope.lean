import Omegyu.Logic.Layout
import Std.Data.TreeMap

/-!
# A finite storage footprint

A footprint contains every intermediate hash input and the displacement
after it. Two accesses to the same location may share an entry. Distinct
preimages or displacements may never claim the same word of the same
region, including after word arithmetic wraps.

The index is an implementation of the check. The public predicate is
`Hash.Separates`, so an author can also provide a proof directly.
-/

namespace Omegyu.Slot

structure Access where
  region : Region
  input : List U256
  offset : Nat
  deriving DecidableEq, Repr

variable (hash : List U256 → U256)

/-- Resolve the chain and collect its accesses in one traversal. -/
def visit (r : Region) (base : U256) : List Hop → Nat → U256 × List Access
  | [], _ => (base, [])
  | h :: rest, after =>
    let (slot, accesses) := visit r base rest h.offset
    let input := h.words ++ [slot + BitVec.ofNat 256 h.offset]
    (hash input, ⟨r, input, after⟩ :: accesses)

theorem visit_spec (r : Region) (base : U256) (used : Footprint) :
    ∀ hops after,
      (visit hash r base hops after).1 = chain hash base hops ∧
      ((∀ a ∈ (visit hash r base hops after).2, used a.region a.input a.offset) ↔
        Used hash (used r) base hops after)
  | [], _ => by simp [visit, chain, Used]
  | h :: rest, after => by
    obtain ⟨same, covered⟩ := visit_spec r base used rest h.offset
    simp only [visit, chain, Used, same, List.forall_mem_cons, covered, and_self, iff_self]

def accesses (p : Placed) (trace : Trace) : List Access :=
  (visit hash p.decl.region (BitVec.ofNat 256 p.base) trace.1.reverse trace.2).2

def footprint (xs : List Access) : Footprint := fun r ws i => ⟨r, ws, i⟩ ∈ xs

theorem visit_covered {p : Placed} {t : Trace} {xs : List Access}
    (sub : accesses hash p t ⊆ xs) :
    Used hash (footprint xs p.decl.region) (BitVec.ofNat 256 p.base) t.1.reverse t.2 :=
  (visit_spec hash _ _ (footprint xs) _ _).2.mp fun _ mem => sub mem

private abbrev Index := Std.TreeMap Nat Access

/-- The upper bit distinguishes regions. The low 256 bits are the physical slot. -/
private def key (r : Region) (slot : U256) : Nat :=
  match r with
  | .persistent => slot.toNat
  | .transient => 2 ^ 256 + slot.toNat

private theorem key_inj {r s : Region} {x y : U256}
    (same : key r x = key s y) : r = s ∧ x = y := by
  have hx := x.isLt
  have hy := y.isLt
  cases r <;> cases s <;> simp only [key] at same <;> try omega
  all_goals exact ⟨rfl, BitVec.eq_of_toNat_eq (by omega)⟩

def Access.slot (a : Access) (hash : List U256 → U256) : U256 :=
  hash a.input + BitVec.ofNat 256 a.offset

private def entries (xs : List Access) : List (Access × U256) :=
  xs.map fun a => (a, a.slot hash)

private def register (m : Index) (e : Access × U256) : Index :=
  m.insert (key e.1.region e.2) e.1

/-- The last writer is immaterial when every write at this address names this access. -/
private theorem indexed (a : Access) (k : Nat) (xs : List (Access × U256)) (m : Index)
    (hit : m[k]? = some a ∨ ∃ e ∈ xs, key e.1.region e.2 = k)
    (unique : ∀ e ∈ xs, key e.1.region e.2 = k → e.1 = a) :
    (xs.foldl register m)[k]? = some a := by
  induction xs generalizing m with
  | nil => simpa using hit
  | cons e xs ih =>
    rw [List.foldl_cons]
    apply ih
    · by_cases eq : key e.1.region e.2 = k
      · left
        rw [register, Std.TreeMap.getElem?_insert, eq]
        simp [unique e List.mem_cons_self eq]
      · rcases hit with h | ⟨b, mem, same⟩
        · left
          simpa [register, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq, eq] using h
        · rcases List.mem_cons.mp mem with rfl | mem
          · contradiction
          exact .inr ⟨b, mem, same⟩
    · exact fun b mem => unique b (List.mem_cons_of_mem _ mem)

private def Consistent (l : Layout) (xs : List (Access × U256)) : Prop :=
  let m := xs.foldl register {}
  ∀ e ∈ xs, m[key e.1.region e.2]? = some e.1 ∧ ¬l.Reserves e.1.region e.2.toNat

private instance (l : Layout) (xs : List (Access × U256)) : Decidable (Consistent l xs) := by
  unfold Consistent
  let m := xs.foldl register {}
  change Decidable (∀ e ∈ xs, m[key e.1.region e.2]? = some e.1 ∧ ¬l.Reserves e.1.region e.2.toNat)
  infer_instance

private theorem consistent_iff (l : Layout) (xs : List Access) :
    Consistent l (entries hash xs) ↔ Hash.Separates hash (footprint xs) l := by
  constructor
  · intro h
    have each (a : Access) (ha : a ∈ xs) := h (a, a.slot hash) (List.mem_map.mpr ⟨a, ha, rfl⟩)
    constructor
    · intro r ws vs i j ha hb same
      have x := (each ⟨r, ws, i⟩ ha).1
      have y := (each ⟨r, vs, j⟩ hb).1
      simp only [Access.slot, same] at x y
      exact (Access.mk.inj (Option.some.inj (x.symm.trans y))).2
    · intro r ws i ha
      exact (each ⟨r, ws, i⟩ ha).2
  · intro sep e mem
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
    refine ⟨indexed _ _ _ _ (.inr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩) ?_, ?_⟩
    · intro b hb eq
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      obtain ⟨reg, slot⟩ := key_inj eq
      obtain ⟨r, ws, i⟩ := a
      obtain ⟨s, vs, j⟩ := c
      change s = r at reg
      subst s
      obtain ⟨rfl, rfl⟩ := sep.entries (r := r) (ws := vs) (ws' := ws) (i := j) (j := i) hc ha slot
      rfl
    · exact sep.clear (r := a.region) (ws := a.input) (i := a.offset) ha

/-- Exact decision for any finite footprint. Each hash is computed once, followed
by a tree lookup and a range check against the roots of the layout. -/
instance (l : Layout) (xs : List Access) : Decidable (Hash.Separates hash (footprint xs) l) :=
  decidable_of_iff _ (consistent_iff hash l xs)

end Omegyu.Slot
