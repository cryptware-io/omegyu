import Omegyu.Compile.Contract

/-!
# The dispatcher runs the method its selector names

`dispatched_run`: with distinct selectors, the dispatcher's code runs the
code of the method whose selector is the selected word, and reverts with no
data when none has it, whatever the depth of its search.  It holds of every
contract: the runtime code refuses to compile with two equal selectors.

Mutations the proof rejects, on 2026-12-13, each made to a copy of
`dispatched` with the proof's text unchanged (the copy unchanged passes):

| Change | Rejected by |
|---|---|
| the search goes left when the word is above the pivot (`.gt` for `.lt`) | `dispatched_run` |
| `compared` tests the selector with `.lt` instead of `.eq` | `compared_run` |
| the right half loses the pivot (`high.tail`) | `dispatched_run` |
-/

namespace Omegyu.Compile

open Ir

/-- The method of a word, among methods with distinct selectors: the first
with it, which is the only one. -/
theorem find?_key {l : List (U256 × Code)} (nodup : (l.map (·.1)).Nodup) {w : U256}
    {x : U256 × Code} : l.find? (·.1 == w) = some x ↔ x ∈ l ∧ x.1 = w := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.nodup_cons] at nodup
    by_cases h : y.1 = w
    · simp only [List.find?_cons, h, beq_self_eq_true, Option.some.injEq, List.mem_cons]
      constructor
      · rintro rfl
        exact ⟨.inl rfl, h⟩
      · rintro ⟨rfl | mem, same⟩
        · rfl
        · exact absurd (List.mem_map.mpr ⟨x, mem, same.trans h.symm⟩) nodup.1
    · have hb : (y.1 == w) = false := by simpa using h
      simp only [List.find?_cons, hb, ih nodup.2, List.mem_cons]
      constructor
      · rintro ⟨mem, same⟩
        exact ⟨.inr mem, same⟩
      · rintro ⟨rfl | mem, same⟩
        · exact absurd same h
        · exact ⟨mem, same⟩

/-- Two lists of methods with distinct selectors that hold the same methods
of a word find the same one. -/
theorem find?_congr {l l' : List (U256 × Code)} (nodup : (l.map (·.1)).Nodup)
    (nodup' : (l'.map (·.1)).Nodup) {w : U256} (same : ∀ x, x.1 = w → (x ∈ l ↔ x ∈ l')) :
    l.find? (·.1 == w) = l'.find? (·.1 == w) := by
  apply Option.ext
  intro x
  rw [find?_key nodup, find?_key nodup']
  constructor
  · rintro ⟨mem, key⟩
    exact ⟨(same x key).mp mem, key⟩
  · rintro ⟨mem, key⟩
    exact ⟨(same x key).mpr mem, key⟩

/-- What the dispatcher should do for a word: run the code of the method
with that selector, or revert with no data. -/
def chosen (methods : List (U256 × Code)) (w : U256) : Code :=
  match methods.find? (·.1 == w) with
  | some (_, code) => code
  | none => revertEmpty

theorem ofBool_ne_zero (b : Bool) : ofBool b ≠ 0 ↔ b = true := by
  cases b <;> decide

/-- A branch runs one of its arms. -/
theorem branch_run (cond : Ir.Expr) (a b : Code) (c : Ir.Context) (s : Scope) (m : Machine) :
    (Code.branch cond a b).run c s m =
      if cond.eval c s.vars ≠ 0 then a.run c s m else b.run c s m := by
  simp only [Code.run]

/-- Comparing in turn runs the first method with the word's selector. -/
theorem compared_run (selected : Ir.Expr) (c : Ir.Context) (s : Scope) (m : Machine) :
    (methods : List (U256 × Code)) →
      (dispatched.compared selected methods).run c s m =
        (chosen methods (selected.eval c s.vars)).run c s m
  | [] => rfl
  | (key, code) :: rest => by
    have step := compared_run selected c s m rest
    simp only [dispatched.compared, List.foldr_cons] at step ⊢
    rw [branch_run]
    simp only [Ir.Expr.eval, Op2.eval, ofBool_ne_zero, chosen, List.find?_cons]
    by_cases h : (key == selected.eval c s.vars) = true
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      simpa only [chosen] using step

/-- The dispatcher runs the method with the word's selector, or reverts with
no data, when no two methods share a selector. -/
theorem dispatched_run (selected : Ir.Expr) (c : Ir.Context) (s : Scope) (m : Machine) :
    (depth : Nat) → (methods : List (U256 × Code)) → (methods.map (·.1)).Nodup →
      (dispatched selected depth methods).run c s m =
        (chosen methods (selected.eval c s.vars)).run c s m
  | 0, methods, _ => by
    simp only [dispatched]
    exact compared_run selected c s m methods
  | depth + 1, methods, nodup => by
    simp only [dispatched, sortForDispatch_eq]
    split
    · exact compared_run selected c s m methods
    · next =>
      generalize hsorted : methods.mergeSort (fun a b => decide (a.1.toNat ≤ b.1.toNat)) = sorted
      have perm : sorted.Perm methods := hsorted ▸ List.mergeSort_perm _ _
      have ordered : sorted.Pairwise fun a b => decide (a.1.toNat ≤ b.1.toNat) = true := by
        rw [← hsorted]
        apply List.pairwise_mergeSort
        · intro a b c ab bc
          simp only [decide_eq_true_eq] at ab bc ⊢
          omega
        · intro a b
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          omega
      have nodupSorted : (sorted.map (·.1)).Nodup := (perm.map _).nodup_iff.mpr nodup
      simp only [List.splitAt_eq]
      generalize hlow : sorted.take (sorted.length / 2) = low
      generalize hhigh : sorted.drop (sorted.length / 2) = high
      have whole : low ++ high = sorted := by rw [← hlow, ← hhigh, List.take_append_drop]
      have mem : ∀ x, x ∈ methods ↔ x ∈ low ∨ x ∈ high := by
        intro x
        rw [← perm.mem_iff, ← whole, List.mem_append]
      have nodupWhole : ((low ++ high).map (·.1)).Nodup := whole ▸ nodupSorted
      rw [List.map_append, List.nodup_append] at nodupWhole
      obtain ⟨nodupLow, nodupHigh, apart⟩ := nodupWhole
      have orderedWhole := whole ▸ ordered
      rw [List.pairwise_append] at orderedWhole
      cases high with
      | nil => exact compared_run selected c s m methods
      | cons top rest =>
        obtain ⟨pivot, code⟩ := top
        rw [branch_run]
        simp only [Ir.Expr.eval, Op2.eval, ofBool_ne_zero]
        -- Every selector below the split is below the pivot, every one after
        -- it at least the pivot.
        have below : ∀ x ∈ low, x.1.toNat < pivot.toNat := by
          intro x hx
          have le := orderedWhole.2.2 x hx (pivot, code) List.mem_cons_self
          simp only [decide_eq_true_eq] at le
          have ne : x.1 ≠ pivot := fun same =>
            apart x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩) pivot (by simp) same
          have : x.1.toNat ≠ pivot.toNat := fun same => ne (BitVec.eq_of_toNat_eq same)
          omega
        have above : ∀ x ∈ (pivot, code) :: rest, pivot.toNat ≤ x.1.toNat := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Nat.le_refl _
          · have := List.rel_of_pairwise_cons orderedWhole.2.1 hx
            simpa using this
        by_cases lt : selected.eval c s.vars < pivot
        · simp only [lt, decide_true, ↓reduceIte]
          rw [dispatched_run selected c s m depth low nodupLow]
          unfold chosen
          rw [find?_congr nodupLow nodup]
          intro x key
          rw [mem x]
          constructor
          · exact .inl
          · rintro (inLow | inHigh)
            · exact inLow
            · have := above x inHigh
              rw [key] at this
              exact absurd lt (by simp only [BitVec.lt_def]; omega)
        · simp only [lt, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [dispatched_run selected c s m depth _ nodupHigh]
          unfold chosen
          rw [find?_congr nodupHigh nodup]
          intro x key
          rw [mem x]
          constructor
          · exact .inr
          · rintro (inLow | inHigh)
            · have := below x inLow
              rw [key] at this
              exact absurd lt (by simp only [BitVec.lt_def, Decidable.not_not]; omega)
            · exact inHigh

end Omegyu.Compile
