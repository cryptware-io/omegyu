import Omegyu.Compile.Emit.Law.Internal

/-!
# What an accepted verdict says

`verdict_inv`: a verdict that accepts found the labels defined once, the
runtime code's size a word, the counter's word below the heap, the heap
below `2 ^ 64`, and a walk of the whole program from an empty stack that
records no jump.  These are the parts of `Setting.Ok` that the certificate
owes, the start of the walk that `check_sound` takes, and the bound on the
heap that lowering's theorems ask (`Sim.Assumes.bounded`).

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `verdict` does not check that the heap starts past the counter's word | `verdict_inv` |
| `verdict` accepts a walk that records jumps | `verdict_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-- The state the walk of a whole program starts from. -/
def start : Sym :=
  { table := (({} : Table).lit 0).1, stack := [], counter := (({} : Table).lit 0).2
    heap := (({} : Table).lit 0).2, pc := 0 }

theorem verdict_inv {program : Ir.Code} {code : Array Instr} {cert : Certificate}
    (h : verdict program code cert = .ok ()) :
    (Prog.of code cert).distinct = true ∧ cert.runtimeSize < 2 ^ 256 ∧
      cert.frame + 32 ≤ cert.heapBase ∧ cert.heapBase < 2 ^ 64 ∧
        walk (Prog.of code cert) {} program start = .ok [] := by
  by_cases distinct : (Prog.of code cert).distinct = true
  · by_cases size : cert.runtimeSize < 2 ^ 256
    · by_cases room : cert.frame + 32 ≤ cert.heapBase
      · by_cases low : cert.heapBase < 2 ^ 64
        · refine ⟨distinct, size, room, low, ?_⟩
          simp only [verdict, distinct, size, room, low, ↓reduceIte] at h
          cases walked : walk (Prog.of code cert) {} program start with
          | error e =>
            simp only [start] at walked
            rw [walked] at h
            cases h
          | ok o =>
            simp only [start] at walked
            rw [walked] at h
            cases o with
            | nil => rfl
            | cons r o => cases h
        · simp only [verdict, distinct, size, room, low, ↓reduceIte] at h
          cases h
      · simp only [verdict, distinct, size, room, ↓reduceIte] at h
        cases h
    · simp only [verdict, distinct, size, ↓reduceIte] at h
      cases h
  · simp only [verdict, distinct] at h
    cases h

end Omegyu.Compile.Emit.Check
