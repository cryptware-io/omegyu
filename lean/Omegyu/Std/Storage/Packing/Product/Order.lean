import Omegyu.Std.Storage.Packing.Layout

/-!
# Field order under tuple grouping

Ignore product boundaries and member names. A choice or an indexed
collection still represents one leaf with its own layout. Accumulate
the suffix directly so each member contributes once.
-/

namespace Omegyu.Std.Packing.Fields

mutual
def leaves : List Ty → List Ty → List Ty
  | [], tail => tail
  | t :: ts, tail => prepend t (leaves ts tail)

private def prepend : Ty → List Ty → List Ty
  | .tuple ts _, tail => leaves ts tail
  | t, tail => t :: tail
end

end Omegyu.Std.Packing.Fields
