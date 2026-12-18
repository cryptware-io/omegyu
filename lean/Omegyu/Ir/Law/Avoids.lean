import Omegyu.Ir.Law.Pass

/-!
# The optimiser leaves the emitter's cells alone

Code the optimiser returns leaves alone the cells the code left alone, from
the same machine: `Code.avoids_optimiseShared`, with no other premise.

The guard is part of the context, so the laws of the passes that keep
every access (folding, numbering, fusing checks, sharing) hold where cells
are guarded too, and give each pass's law here by rewriting.  The passes
that remove accesses (dead bindings, remembering) keep what code does up
to the cells it touched (`Outcome.Refines`), which is enough.  No pass adds
an access: a pass that did would fail its law under a guard.

A run that leaves the cells alone is the run with none guarded
(`Avoids.run_eq`), so the emitter can take the meaning of the code it
emits from either.

Each law here rests on a pass's law.  Mutations of the passes that add an
access and keep what code does where no cell is guarded: a copy of the
word at 0 onto itself.  Each made, seen to be rejected by the law the one
here rests on, and undone on 2026-12-13:

| Mutation | Rejected at | Law here |
|---|---|---|
| folding copies before a branch on a constant | `run_prune` | `avoids_fold` |
| numbering copies before a branch the path decides | `run_numberUnder` | `avoids_number` |
| remembering copies for a write of what memory holds | `refines_walk` | `avoids_remember` |
| sweeping turns a binding nothing reads into a load at 0 | `refines_dead` | `avoids_dead` |
| fusing copies before a fused check | `run_joined` | `avoids_fuse` |
| sharing copies before the code it accepts | `run_share` | `avoids_share` |
| the optimiser copies first | `refines_optimiseShared` | `avoids_optimiseShared` |
| a load reads zero where cells are guarded (`Semantics.lean`) | `run_refines` | `Avoids.run_eq` |
-/

namespace Omegyu.Ir

/-- What refines a run that leaves the cells alone leaves them alone. -/
theorem Outcome.Refines.untouched {guard : Option Cells} {o' o : Outcome}
    (h : Outcome.Refines guard o' o) (untouched : o ≠ .touched) : o' ≠ .touched :=
  h.eq_of_untouched untouched ▸ untouched

/-- Code that leaves cells alone does what it does with no cell guarded. -/
theorem Avoids.run_eq {cells : Cells} {c : Context} {code : Code} {m : Machine}
    (avoids : Avoids cells c code m) (unguarded : c.cells = none) :
    code.run { c with cells := some cells } {} m = code.run c {} m := by
  have refines := Code.run_refines { c with cells := some cells } (guard := none) (.inl rfl) code
    (Scope.lawful_empty _).refines m
  have same : ({ { c with cells := some cells } with cells := none } : Context) = c := by
    cases c
    simp_all
  rw [same] at refines
  exact (refines.eq_of_untouched avoids).symm

namespace Code

variable {cells : Cells} {c : Context} {code : Code} {m : Machine}

/-- Folded code leaves alone the cells the code did. -/
theorem avoids_fold (avoids : Avoids cells c code m) : Avoids cells c code.fold m := by
  rw [Avoids, run_fold]
  exact avoids

/-- Numbered code leaves alone the cells the code did. -/
theorem avoids_number (avoids : Avoids cells c code m) : Avoids cells c code.number m := by
  rw [Avoids, run_number]
  exact avoids

/-- Code with what the path makes redundant removed leaves alone the cells
the code did. -/
theorem avoids_remember (avoids : Avoids cells c code m) : Avoids cells c code.remember m :=
  (refines_remember _ code (Scope.lawful_empty _) m).untouched avoids

/-- Code without the bindings nothing reads leaves alone the cells the code
did. -/
theorem avoids_dead (avoids : Avoids cells c code m) : Avoids cells c code.dead m :=
  (refines_dead _ code (Scope.lawful_empty _) m).untouched avoids

/-- Fused code leaves alone the cells the code did. -/
theorem avoids_fuse (avoids : Avoids cells c code m) : Avoids cells c code.fuse m := by
  rw [Avoids, run_fuse]
  exact avoids

/-- Shared code leaves alone the cells the code did. -/
theorem avoids_share (prices : Outline.Prices) (avoids : Avoids cells c code m) :
    Avoids cells c (code.share prices) m := by
  rw [Avoids, run_share]
  exact avoids

/-- The passes before checks fuse leave alone the cells the code did. -/
theorem avoids_improve (avoids : Avoids cells c code m) : Avoids cells c code.improve m :=
  avoids_dead (avoids_number (avoids_fold (avoids_remember (avoids_number (avoids_fold avoids)))))

/-- Code optimised with sharing leaves alone the cells the code did. -/
theorem avoids_optimiseShared (prices : Outline.Prices) (avoids : Avoids cells c code m) :
    Avoids cells c (code.optimiseShared prices) m :=
  avoids_fuse (avoids_improve (avoids_share prices (avoids_improve avoids)))

end Code
end Omegyu.Ir
