import Omegyu.Compile.Assembly.Check

/-!
# The checker reads the programs it relates

The atoms the checker walks are those of the program that assembly means
(`Code.atoms_of`), and a label it looks up in its index is the atom that
defines the label first, whenever `Code.indexed` accepts the index
(`Code.target_of`).  The pairs `check` finds relate the two starts and are
closed: every pair's stretch is checked with the pairs it needs among them
(`check_closed`).

Mutations, each made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `Code.indexed` does not check that the index gives the first definition | `indexed_spec` |
| `closed` does not check that the pairs a stretch needs are found | `closed_has` |
| `check` does not ask for the pair of the two starts | `check_closed` |
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Atom Instr Label)
open Omegyu.Evm.Asm (Program)

namespace Code

theorem atoms_of (code : Array Instr) (codeEnd i : Nat) :
    (Code.of code).atoms[i]? = (Program.ofCode code codeEnd).atoms[i]? := by
  simp [Code.of, Program.ofCode]

/-- What `indexed` checks of the index of labels. -/
theorem indexed_spec {c : Code} (h : c.indexed = true) :
    (∀ l i : Nat, c.labels[l]? = some (some i) → c.atoms[i]? = some (Atom.label l)) ∧
      ∀ i l : Nat, c.atoms[i]? = some (Atom.label l) →
        ∃ j, c.target l = some j ∧ j ≤ i := by
  simp only [indexed, Bool.and_eq_true] at h
  obtain ⟨labels, atoms⟩ := h
  rw [Array.all_eq_true] at labels atoms
  constructor
  · intro l i e
    obtain ⟨lt, at_⟩ := Array.getElem?_eq_some_iff.mp e
    have := labels l (by simpa using lt)
    simp only [Array.getElem_zipIdx, Nat.zero_add, at_, beq_iff_eq] at this
    exact this
  · intro i l e
    obtain ⟨lt, at_⟩ := Array.getElem?_eq_some_iff.mp e
    have := atoms i (by simpa using lt)
    simp only [Array.getElem_zipIdx, Nat.zero_add, at_, Option.any_eq_true,
      decide_eq_true_eq] at this
    exact this

/-- The label an index accepted gives is the first atom that defines it. -/
theorem target_eq {c : Code} (h : c.indexed = true) (l : Label) :
    c.target l = c.atoms.toList.findIdx? (· == .label l) := by
  obtain ⟨labels, atoms⟩ := indexed_spec h
  cases t : c.target l with
  | some j =>
    have def_ : c.atoms[j]? = some (.label l) := by
      apply labels l j
      simp only [target] at t
      cases e : c.labels[l]? with
      | none => simp [e] at t
      | some x => simp [e] at t; simp [t]
    symm
    rw [List.findIdx?_eq_some_iff_getElem]
    obtain ⟨lt, at_⟩ := Array.getElem?_eq_some_iff.mp def_
    refine ⟨by simpa using lt, by simp [at_], ?_⟩
    intro i lt' same
    have earlier : c.atoms[i]? = some (.label l) := by
      rw [Array.getElem?_eq_getElem (by omega)]
      simpa using same
    obtain ⟨j', t', le⟩ := atoms i l earlier
    rw [t] at t'
    cases t'
    omega
  | none =>
    symm
    rw [List.findIdx?_eq_none_iff]
    intro a mem
    rw [Bool.eq_false_iff]
    intro same
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
    have : c.atoms[i]? = some (.label l) := by
      rw [Array.getElem?_eq_getElem (by simpa using lt)]
      simpa using same
    obtain ⟨j, t', _⟩ := atoms i l this
    rw [t] at t'
    cases t'

theorem target_of {code : Array Instr} (h : (Code.of code).indexed = true) (codeEnd : Nat)
    (l : Label) : (Code.of code).target l = (Program.ofCode code codeEnd).target l := by
  rw [target_eq h]
  simp [Code.of, Program.ofCode, Program.target]

end Code

/-- Each pair `closed` accepts has its stretch checked, with the pairs it
needs among those found. -/
theorem closed_has {orig opt : Code} {found : Pairs} (h : closed orig opt found = true)
    {p q : Nat} (has : found.has p q = true) :
    ∃ needed, explore orig opt p q = .ok needed ∧
      ∀ pq ∈ needed, found.has pq.1 pq.2 = true := by
  simp only [Pairs.has] at has
  cases e : found[p]? with
  | none => simp [e] at has
  | some qs =>
    simp only [e, Option.getD_some, List.contains_iff_mem] at has
    obtain ⟨lt, at_⟩ := Array.getElem?_eq_some_iff.mp e
    simp only [closed] at h
    rw [Array.all_eq_true] at h
    have := h p (by simpa using lt)
    simp only [Array.getElem_zipIdx, Nat.zero_add, at_, List.all_eq_true] at this
    have := this q has
    split at this
    · next needed ex =>
      refine ⟨needed, ex, ?_⟩
      simpa using this
    · cases this

/-- What `check` establishes: the labels of both programs indexed, and pairs
closed that relate the two starts. -/
theorem check_closed {code improved : Array Instr} (h : check code improved = true) :
    (Code.of code).indexed = true ∧ (Code.of improved).indexed = true ∧
      ∃ found : Pairs, found.has 0 0 = true ∧
        closed (Code.of code) (Code.of improved) found = true := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  refine ⟨a, b, ?_⟩
  split at c
  · next found _ =>
    simp only [Bool.and_eq_true] at c
    exact ⟨found, c.1, c.2⟩
  · cases c

end Omegyu.Compile.Assembly.Check
