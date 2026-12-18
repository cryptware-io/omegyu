import Omegyu.Compile.Assembly.Check.Walk
import Omegyu.Compile.Assembly.Law.Sym

/-!
# A walk's state and the stack it describes

A state of the walk (`Omegyu/Compile/Assembly/Check/Walk.lean`) describes a
stack from a start: its values above the start's, then the start's from
`base` down (`Stack`).  Reading deeper (`Side.fill`) describes the same
stack while the start holds the values read (`Stack.fill`), and otherwise
the stack is shorter than the walk read (`Stack.short`).  Taking operands
off splits the stack there (`Stack.take`).  A walk only adds to what it
records: the effects and the depths are pushed, and a use is recorded once
with the number of effects before it (`Side.Grows`).

Mutations, each made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `Side.fill` records one value of the start read too few | `Side.fill_gt` |
| `Side.use` lets a label through | `use_fields` |
| `Side.use` records no use of a value of the start | `use_fields` |
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Label)
open Omegyu.Evm.Asm (Val)

/-- A stack that a walk's values describe from a start. -/
structure Stack (E : Env) (s : Side) (stack : List Val) : Prop where
  base : s.base ≤ E.entry.length
  defined : ∀ x ∈ s.top, (Sym.eval E x).isSome
  eq : stack = s.top.map (Sym.value E) ++ E.entry.drop s.base

/-- A list read from a position on, the first values listed. -/
theorem drop_range' {l : List Val} {a k : Nat} (h : a + k ≤ l.length) :
    l.drop a = (List.range' a k).map (fun i => l[i]?.getD (.word 0)) ++ l.drop (a + k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.cons_append, List.drop_eq_getElem_cons (by omega),
      ih (a := a + 1) (by omega), show a + 1 + k = a + (k + 1) by omega,
      List.getElem?_eq_getElem (show a < l.length by omega)]
    rfl

theorem Side.fill_le {s : Side} {n : Nat} (h : n ≤ s.top.length) : s.fill n = s := by
  simp [Side.fill, Nat.sub_eq_zero_of_le h]

theorem Side.fill_gt {s : Side} {n : Nat} (h : s.top.length < n) :
    s.fill n = { s with top := s.top ++ (List.range' s.base (n - s.top.length)).map .slot,
                        base := s.base + (n - s.top.length) } := by
  simp only [Side.fill, show n - s.top.length ≠ 0 by omega, ↓reduceIte]

namespace Stack

/-- Reading deeper describes the same stack while the start holds the values
read. -/
theorem fill {E : Env} {s : Side} {stack : List Val} (st : Stack E s stack) (n : Nat)
    (deep : (s.fill n).base ≤ E.entry.length) :
    Stack E (s.fill n) stack ∧ n ≤ (s.fill n).top.length := by
  by_cases h : n ≤ s.top.length
  · rw [Side.fill_le h]
    exact ⟨st, h⟩
  · rw [Side.fill_gt (by omega)] at deep ⊢
    simp only at deep ⊢
    refine ⟨⟨deep, ?_, ?_⟩, by simp; omega⟩
    · intro x mem
      rcases List.mem_append.mp mem with top | slots
      · exact st.defined x top
      · obtain ⟨i, range, rfl⟩ := List.mem_map.mp slots
        simp only [List.mem_range'_1] at range
        simp [Sym.eval, List.getElem?_eq_getElem (show i < E.entry.length by omega)]
    · rw [st.eq, List.map_append, List.append_assoc, drop_range' deep]
      simp [Sym.value, Sym.eval]

/-- A stack shorter than the walk reads. -/
theorem short {E : Env} {s : Side} {stack : List Val} (st : Stack E s stack) (n : Nat)
    (deep : E.entry.length < (s.fill n).base) : stack.length < n := by
  have base := st.base
  rw [st.eq]
  by_cases h : n ≤ s.top.length
  · rw [Side.fill_le h] at deep
    omega
  · rw [Side.fill_gt (by omega)] at deep
    simp only at deep
    simp
    omega

/-- Operands taken off: the stack is their values on the rest. -/
theorem take {E : Env} {s : Side} {stack : List Val} (st : Stack E s stack) (n : Nat)
    (deep : (s.take n).2.base ≤ E.entry.length) :
    (s.take n).1.length = n ∧ (∀ x ∈ (s.take n).1, (Sym.eval E x).isSome) ∧
      ∃ rest, stack = (s.take n).1.map (Sym.value E) ++ rest ∧ Stack E (s.take n).2 rest := by
  simp only [Side.take] at deep ⊢
  obtain ⟨st', long⟩ := st.fill n deep
  refine ⟨by simp; omega, fun x mem => st'.defined x (List.mem_of_mem_take mem), ?_⟩
  refine ⟨((s.fill n).top.drop n).map (Sym.value E) ++ E.entry.drop (s.fill n).base, ?_,
    ⟨deep, fun x mem => st'.defined x (List.mem_of_mem_drop mem), rfl⟩⟩
  rw [st'.eq, ← List.append_assoc, ← List.map_append, List.take_append_drop]

/-- A stack shorter than the operands taken. -/
theorem take_short {E : Env} {s : Side} {stack : List Val} (st : Stack E s stack) (n : Nat)
    (deep : E.entry.length < (s.take n).2.base) : stack.length < n :=
  st.short n deep

end Stack

/-! ## What a walk records -/

namespace Side

/-- What a step keeps or adds to: the counter aside, the effects and
depths only grow by pushes, the depth read only grows, and each use is
kept, a new one with the effects made so far. -/
structure Grows (s s' : Side) : Prop where
  effects : ∃ more, s'.effects = s.effects ++ more
  needs : ∃ more, s'.needs = s.needs ++ more
  base : s.base ≤ s'.base
  uses : ∃ more, s'.uses = more ++ s.uses ∧ ∀ u ∈ more, s.effects.size ≤ u.2

theorem Grows.refl (s : Side) : Grows s s :=
  ⟨⟨#[], by simp⟩, ⟨#[], by simp⟩, Nat.le_refl _, ⟨[], by simp, by simp⟩⟩

theorem Grows.trans {s s' s'' : Side} (a : Grows s s') (b : Grows s' s'') : Grows s s'' := by
  obtain ⟨⟨e, he⟩, ⟨n, hn⟩, base, ⟨u, hu, uk⟩⟩ := a
  obtain ⟨⟨e', he'⟩, ⟨n', hn'⟩, base', ⟨u', hu', uk'⟩⟩ := b
  refine ⟨⟨e ++ e', by rw [he', he, Array.append_assoc]⟩,
    ⟨n ++ n', by rw [hn', hn, Array.append_assoc]⟩, Nat.le_trans base base',
    ⟨u' ++ u, by rw [hu', hu, List.append_assoc], ?_⟩⟩
  intro x mem
  rcases List.mem_append.mp mem with m | m
  · have := uk' x m
    rw [he] at this
    simp at this
    omega
  · exact uk x m

/-- A step that changes only the values and the counter. -/
theorem Grows.of_same {s s' : Side} (e : s'.effects = s.effects) (n : s'.needs = s.needs)
    (b : s.base ≤ s'.base) (u : s'.uses = s.uses) : Grows s s' :=
  ⟨⟨#[], by simp [e]⟩, ⟨#[], by simp [n]⟩, b, ⟨[], by simp [u], by simp⟩⟩

theorem fill_fields (s : Side) (n : Nat) :
    (s.fill n).pc = s.pc ∧ (s.fill n).effects = s.effects ∧ (s.fill n).needs = s.needs ∧
      (s.fill n).uses = s.uses ∧ s.base ≤ (s.fill n).base := by
  by_cases h : n ≤ s.top.length
  · simp [fill_le h]
  · simp [fill_gt (show s.top.length < n by omega)]

theorem take_fields (s : Side) (n : Nat) :
    (s.take n).2.pc = s.pc ∧ (s.take n).2.effects = s.effects ∧
      (s.take n).2.needs = s.needs ∧ (s.take n).2.uses = s.uses ∧
      s.base ≤ (s.take n).2.base := by
  simpa [take] using fill_fields s n

theorem use_fields {s s' : Side} {x : Sym} (h : s.use x = some s') :
    s'.pc = s.pc ∧ s'.top = s.top ∧ s'.base = s.base ∧ s'.effects = s.effects ∧
      s'.needs = s.needs ∧ (∃ more, s'.uses = more ++ s.uses ∧
        ∀ u ∈ more, u.2 = s.effects.size ∧ x = .slot u.1) ∧
      (∀ l, x ≠ .label l) ∧ (∀ j, x = .slot j → ∃ k, (j, k) ∈ s'.uses) := by
  unfold use at h
  split at h
  · next j =>
    split at h
    · next any =>
      cases h
      obtain ⟨u, mem, e⟩ := List.any_eq_true.mp any
      refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨[], by simp, by simp⟩, by simp, ?_⟩
      intro j' e'
      cases e'
      exact ⟨u.2, by simp only [beq_iff_eq] at e; rw [← e]; exact mem⟩
    · cases h
      refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨[(j, s.effects.size)], by simp, by simp⟩, by simp, ?_⟩
      intro j' e'
      cases e'
      exact ⟨s.effects.size, by simp⟩
  · cases h
  · next x ns nl =>
    cases h
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨[], by simp, by simp⟩, ?_, ?_⟩
    · intro l e
      exact nl l e
    · intro j e
      exact absurd e (ns j)

theorem useAll_fields {s s' : Side} {xs : List Sym} (h : s.useAll xs = some s') :
    s'.pc = s.pc ∧ s'.top = s.top ∧ s'.base = s.base ∧ s'.effects = s.effects ∧
      s'.needs = s.needs ∧ (∃ more, s'.uses = more ++ s.uses ∧
        ∀ u ∈ more, u.2 = s.effects.size ∧ .slot u.1 ∈ xs) ∧
      (∀ x ∈ xs, ∀ l, x ≠ .label l) ∧ (∀ j, .slot j ∈ xs → ∃ k, (j, k) ∈ s'.uses) := by
  induction xs generalizing s with
  | nil =>
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨[], by simp, by simp⟩, by simp, by simp⟩
  | cons x xs ih =>
    simp only [useAll, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    obtain ⟨pc₁, top₁, base₁, eff₁, needs₁, ⟨m₁, u₁, k₁⟩, nl₁, sl₁⟩ := use_fields h₁
    obtain ⟨pc₂, top₂, base₂, eff₂, needs₂, ⟨m₂, u₂, k₂⟩, nl₂, sl₂⟩ := ih h₂
    refine ⟨pc₂.trans pc₁, top₂.trans top₁, base₂.trans base₁, eff₂.trans eff₁,
      needs₂.trans needs₁, ⟨m₂ ++ m₁, by rw [u₂, u₁, List.append_assoc], ?_⟩, ?_, ?_⟩
    · intro u mem
      rcases List.mem_append.mp mem with m | m
      · obtain ⟨k, sl⟩ := k₂ u m
        exact ⟨by rw [k, eff₁], List.mem_cons_of_mem _ sl⟩
      · obtain ⟨k, sl⟩ := k₁ u m
        exact ⟨k, by rw [← sl]; exact List.mem_cons_self⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact nl₁
      · exact nl₂ y m
    · intro j mem
      rcases List.mem_cons.mp mem with e | m
      · obtain ⟨k, mem'⟩ := sl₁ j e.symm
        exact ⟨k, by rw [u₂]; exact List.mem_append_right _ mem'⟩
      · exact sl₂ j m

/-- `useAll` fails only on a label. -/
theorem useAll_none {s : Side} {xs : List Sym} (h : s.useAll xs = none) :
    ∃ l, .label l ∈ xs := by
  induction xs generalizing s with
  | nil => cases h
  | cons x xs ih =>
    simp only [useAll, Option.bind_eq_none_iff] at h
    cases e : s.use x with
    | none =>
      unfold use at e
      split at e
      · split at e <;> cases e
      · next l => exact ⟨l, by simp⟩
      · cases e
    | some s₁ =>
      obtain ⟨l, mem⟩ := ih (h s₁ e)
      exact ⟨l, List.mem_cons_of_mem _ mem⟩

end Side

end Omegyu.Compile.Assembly.Check
