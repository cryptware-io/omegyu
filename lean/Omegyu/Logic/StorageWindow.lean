import Omegyu.Lang.Call
import Omegyu.Logic.Layout

/-!
# Reserving intervals below hashed storage headers

Check fixed roots and ranges of hash offsets in one sorted pass per region.
Compare two consecutive copies of the slot space. A range crossing slot
zero in the first copy then intersects the next copy of any range it hits.
Neither the size of a range nor the distance between roots affects the
number of entries sorted.
-/

namespace Omegyu

def Compile.keccakWords (ws : List U256) : U256 := U256.ofBytes (Keccak.hash (wordBytes ws))

namespace Slot

structure Window where
  region : Region
  input : List U256
  size : Nat

namespace Window

def footprint (xs : List Window) : Footprint :=
  fun r ws i => ∃ x ∈ xs, x.region = r ∧ x.input = ws ∧ i < x.size

private structure Interval where
  start : Nat
  size : Nat
  source : Option (List U256)

private abbrev space := 2 ^ 256

private def copies (x : Interval) : List Interval :=
  if x.size = 0 then [] else [x, { x with start := x.start + space }]

private def sorted (hash : List U256 → U256) (l : Layout) (xs : List Window)
    (r : Region) : List Interval :=
  let fixed := l.placed.flatMap fun p =>
    if p.decl.region = r then copies ⟨p.base, p.decl.shape.span, none⟩ else []
  let dynamic := xs.flatMap fun x =>
    if x.region = r then copies ⟨(hash x.input).toNat, x.size, some x.input⟩ else []
  (fixed ++ dynamic).mergeSort fun a b => a.start ≤ b.start

private def clearFrom (last : Nat) : List Interval → Bool
  | [] => true
  | a :: rest => decide (last ≤ a.start) && clearFrom (a.start + a.size) rest

/-- Every occurrence of a covered address has the same source and displacement. -/
private theorem unique {last : Nat} {xs : List Interval} (ok : clearFrom last xs = true)
    {n : Nat} {a b : Interval} (ha : a ∈ xs) (hb : b ∈ xs)
    (ina : a.start ≤ n ∧ n < a.start + a.size)
    (inb : b.start ≤ n ∧ n < b.start + b.size) : a = b := by
  have bound {p : Nat} {ys : List Interval} (h : clearFrom p ys = true) {c : Interval}
      (mem : c ∈ ys) : p ≤ c.start := by
    induction ys generalizing p with
    | nil => contradiction
    | cons x ys ih =>
      simp only [clearFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp mem with rfl | m
      · exact h.1
      · have := ih h.2 m
        omega
  induction xs generalizing last with
  | nil => contradiction
  | cons x xs ih =>
    simp only [clearFrom, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
    · rfl
    · have := bound ok.2 mb
      omega
    · have := bound ok.2 ma
      omega
    · exact ih ok.2 ma mb

variable {hash : List U256 → U256} {l : Layout} {xs : List Window}

/-- The range index can also certify a caller-supplied domain of hash inputs. -/
def check (hash : List U256 → U256) (l : Layout) (xs : List Window) : Bool :=
  xs.all (fun x => x.size ≤ space) &&
  clearFrom 0 (sorted hash l xs .persistent) && clearFrom 0 (sorted hash l xs .transient)

private theorem locate (ok : check hash l xs = true)
    {r : Region} {ws : List U256} {i : Nat} (hit : footprint xs r ws i) :
    ∃ a ∈ sorted hash l xs r, a.source = some ws ∧ i < a.size ∧
      a.start + i = (hash ws + BitVec.ofNat 256 i).toNat + space := by
  obtain ⟨x, mem, rfl, rfl, hi⟩ := hit
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have sz := ok.1.1 x mem
  have lt := (hash x.input).isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < space by omega)]
  let a : Interval := ⟨(hash x.input).toNat, x.size, some x.input⟩
  have includeCopies {b : Interval} (inCopies : b ∈ copies a) :
      b ∈ sorted hash l xs x.region := by
    apply List.mem_mergeSort.mpr
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, mem, by simpa [a] using inCopies⟩)
  have nz : a.size ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  by_cases small : (hash x.input).toNat + i < space
  · refine ⟨{ a with start := a.start + space }, includeCopies (by simp [copies, nz]), rfl, hi, ?_⟩
    simp only [a, Nat.mod_eq_of_lt small]
    omega
  · refine ⟨a, includeCopies (by simp [copies, nz]), rfl, hi, ?_⟩
    simp only [a]
    unfold space at small sz ⊢
    omega

theorem separates (ok : check hash l xs = true) : Hash.Separates hash (footprint xs) l := by
  have ordered (r : Region) : clearFrom 0 (sorted hash l xs r) = true := by
    have h := ok
    simp only [check, Bool.and_eq_true] at h
    cases r
    · exact h.1.2
    · exact h.2
  constructor
  · intro r ws vs i j x y same
    obtain ⟨a, ha, wa, ia, ea⟩ := locate ok x
    obtain ⟨b, hb, wb, jb, eb⟩ := locate ok y
    rw [same] at ea
    obtain rfl := unique (ordered r) ha hb (n := a.start + i) (by omega) (by omega)
    exact ⟨Option.some.inj (wa.symm.trans wb), by omega⟩
  · intro r ws i x used
    obtain ⟨a, ha, wa, ia, ea⟩ := locate ok x
    obtain ⟨p, mem, reg, lo, hi⟩ := used
    simp only [Placed.stop] at hi
    have nz : p.decl.shape.span ≠ 0 := by omega
    let b : Interval := ⟨p.base + space, p.decl.shape.span, none⟩
    have hb : b ∈ sorted hash l xs r := by
      apply List.mem_mergeSort.mpr
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, mem, by simp [reg, b, copies, nz]⟩)
    have eq := unique (ordered r) ha hb (n := a.start + i) (by omega) (by simp only [b]; omega)
    rw [eq] at wa
    contradiction

end Window
end Slot

namespace Layout

open Slot

/-- One hashed data section, including headers embedded in its first
element. Additional elements and keyed entries depend on the reached input. -/
private def payload (r : Region) (slot : U256) (width : Nat)
    (nested : U256 → List Window) : List Window :=
  if width = 0 then [] else
    ⟨r, [slot], width⟩ :: nested (Compile.keccakWords [slot])

private def next (slot : U256) (n : Nat) := slot + BitVec.ofNat 256 n

mutual
private def valueHeaders (r : Region) : Ty → U256 → List Window
  | .bytes, slot | .string, slot => [⟨r, [slot], 1⟩]
  | .array a, slot => payload r slot a.size (valueHeaders r a)
  | .vector a n _, slot =>
    if a.dynamic then (List.range n).flatMap fun i => valueHeaders r a (next slot (i * a.size))
    else []
  | .tuple ts _, slot => memberHeaders r ts slot
  | .sum ts _ _, slot => memberHeaders r ts (next slot (Ty.tagWords ts.length))
  | _, _ => []

private def memberHeaders (r : Region) : List Ty → U256 → List Window
  | [], _ => []
  | t :: ts, slot => valueHeaders r t slot ++ memberHeaders r ts (next slot t.size)
end

mutual
private def shapeHeaders (r : Region) : Shape → U256 → List Window
  | .value t, slot => valueHeaders r t slot
  | .prod a b, slot => shapeHeaders r a slot ++ shapeHeaders r b (next slot a.span)
  | .sum alts, slot => altHeaders r alts (next slot 1)
  | .list e, slot => payload r slot e.span (shapeHeaders r e)
  | .map .., _ | .gap .., _ => []

private def altHeaders (r : Region) : List Shape → U256 → List Window
  | [], _ => []
  | t :: ts, slot => shapeHeaders r t slot ++ altHeaders r ts (next slot t.span)
end

/-- The data starts determined by declaration and placement. A mapping
requires a key, so its entries are checked in the execution domain. -/
def headers (l : Layout) : List Window :=
  l.placed.flatMap fun p => shapeHeaders p.decl.region p.decl.shape (BitVec.ofNat 256 p.base)

/-- Check both regions before linking a deployable image. -/
def checkedHeaders (l : Layout) : Bool :=
  let xs := l.headers
  xs.isEmpty || Window.check Compile.keccakWords l xs

theorem headers_separate {l : Layout} (ok : l.checkedHeaders = true) :
    Hash.Separates Compile.keccakWords (Window.footprint l.headers) l := by
  simp only [checkedHeaders, Bool.or_eq_true, List.isEmpty_iff] at ok
  rcases ok with empty | clear
  · rw [empty]
    constructor <;> simp [Window.footprint]
  · exact Window.separates clear

end Layout

end Omegyu
