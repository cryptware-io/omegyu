import Omegyu.Ir.Pass
import Omegyu.Ir.Law.Checks
import Omegyu.Ir.Law.Dead
import Omegyu.Ir.Law.Fold
import Omegyu.Ir.Law.Memory
import Omegyu.Ir.Law.Number
import Omegyu.Ir.Law.Outline

/-!
# The optimiser keeps what code does

Optimised code ends every call as the code did, from every machine and in
every scope: `Code.run_optimise`, the laws of the passes in the order they
run.  A pass added to `Code.optimise` without a law breaks this proof.
The compiler runs `Code.optimiseShared`, which shares repeated code as
procedures between two rounds of those passes; `Code.run_optimiseShared`
composes their laws with that of `Code.share`.

The laws hold in a context that guards no cell.  Where cells are guarded,
optimised code does what the code did, or the code touched them where an
access the passes removed would have: `Code.refines_optimiseShared`, from
which the laws follow.

A mutation of `Pass.lean`, made, seen to be rejected here and undone on
2026-12-12:

| Mutation | Rejected at |
|---|---|
| the last pass negates every expression in place of fusing checks | `run_optimise` |

And on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| optimised code first copies the word at 0 onto itself | `refines_optimiseShared` |
-/

namespace Omegyu.Ir.Code

/-- The passes before checks fuse keep what code does, or the code touched
guarded cells where an access they removed would have. -/
theorem refines_improve (c : Context) (code : Code) {s : Scope} (lawful : s.Lawful c.cells)
    (m : Machine) : Outcome.Refines c.cells (code.improve.run c s m) (code.run c s m) := by
  rw [improve]
  refine (refines_dead c _ lawful m).trans ?_
  rw [run_number, run_fold]
  refine (refines_remember c _ lawful m).trans ?_
  rw [run_number, run_fold]
  exact .refl _ _

/-- Optimised code does what the code did, or the code touched guarded
cells where an access it lost would have. -/
theorem refines_optimise (c : Context) (code : Code) {s : Scope} (lawful : s.Lawful c.cells)
    (m : Machine) : Outcome.Refines c.cells (code.optimise.run c s m) (code.run c s m) := by
  rw [optimise, run_fuse]
  exact refines_improve c code lawful m

/-- Code optimised with sharing does what the code did, or the code touched
guarded cells where an access it lost would have. -/
theorem refines_optimiseShared (c : Context) (prices : Outline.Prices) (code : Code) {s : Scope}
    (lawful : s.Lawful c.cells) (m : Machine) :
    Outcome.Refines c.cells ((code.optimiseShared prices).run c s m) (code.run c s m) := by
  rw [optimiseShared, run_fuse]
  refine (refines_improve c _ lawful m).trans ?_
  rw [run_share]
  exact refines_improve c code lawful m

/-- Optimised code does what the code did. -/
theorem run_optimise (c : Context) (code : Code) (s : Scope) (m : Machine)
    (unguarded : c.cells = none) : code.optimise.run c s m = code.run c s m :=
  (refines_optimise c code (Scope.lawful_unguarded unguarded s) m).eq_of_unguarded unguarded

/-- The passes before checks fuse keep what code does. -/
theorem run_improve (c : Context) (code : Code) (s : Scope) (m : Machine)
    (unguarded : c.cells = none) : code.improve.run c s m = code.run c s m :=
  (refines_improve c code (Scope.lawful_unguarded unguarded s) m).eq_of_unguarded unguarded

/-- Code optimised with sharing does what the code did. -/
theorem run_optimiseShared (c : Context) (prices : Outline.Prices) (code : Code) (s : Scope)
    (m : Machine) (unguarded : c.cells = none) :
    (code.optimiseShared prices).run c s m = code.run c s m :=
  (refines_optimiseShared c prices code (Scope.lawful_unguarded unguarded s) m).eq_of_unguarded
    unguarded

end Omegyu.Ir.Code
