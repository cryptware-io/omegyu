import Omegyu.Ir.Pass.Checks
import Omegyu.Ir.Pass.Dead
import Omegyu.Ir.Pass.Fold
import Omegyu.Ir.Pass.Memory
import Omegyu.Ir.Pass.Number
import Omegyu.Ir.Pass.Outline

/-!
# The optimiser

The passes on intermediate code, in the order they run.  Each keeps what
code does, which its law in `Omegyu/Ir/Law/` states.
-/

namespace Omegyu.Ir.Code

/-- The passes before checks fuse.  Folding runs again after the passes
that learn what a path established, which leave constants behind. -/
def improve (code : Code) : Code := code.fold.number.remember.fold.number.dead

/-- The code, optimised.  Checks fuse last, on the code that is emitted, as
value numbering rewrites the conditions of branches and not the
disjunctions fusion builds. -/
def optimise (code : Code) : Code := code.improve.fuse

/-- The code optimised with its repeated runs shared as procedures
(`Code.share`), and optimised again. -/
def optimiseShared (code : Code) (prices : Outline.Prices := {}) : Code :=
  (code.improve.share prices).improve.fuse

end Omegyu.Ir.Code
