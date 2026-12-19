import Omegyu.Lang.Contract
import Omegyu.Logic.Layout

/-!
# Ownership at the deployed boundary

These laws range over the actual entries of the finished
contract. Ownership precedes layout deduplication. Distinct names
alone do not imply distinct physical ranges, so both facts are used.

Well-typed mutations with a passing control
* Allowing a shared declaration to alias a single owner broke `exclusive`.
* Skipping constructors or entry checks broke `permitted_init` or `permitted`.
* Dropping the receiver from the claims inventory broke all three.
* Binding both placements to one owner broke `separate_slots`.
-/

namespace Omegyu.Contract

/-- All the claims, retaining duplicate occurrences. -/
def claims (C : Contract) : List Reservation := C.entries.flatMap Method.claims

variable (C : Contract)

theorem exclusive {i j : Nat} (hi : i < C.claims.length) (hj : j < C.claims.length)
    (before : i < j) (single : C.claims[i].single = true ∨ C.claims[j].single = true) :
    C.claims[i].root.Distinct C.claims[j].root := by
  have pair : C.claims.Pairwise Reservation.Compatible := C.ownership.unique
  rcases List.pairwise_iff_getElem.mp pair i j hi hj before with distinct | shared
  · exact distinct
  · rcases single with yes | yes
    · exact False.elim (Bool.noConfusion (yes.symm.trans shared.1))
    · exact False.elim (Bool.noConfusion (yes.symm.trans shared.2))

theorem permitted_init {r : Reservation} (claimed : r ∈ C.claims)
    (args : Values C.ctorParams) :
    Stmt.Protected r.root r.initial (Fn.apply C.ctor args) :=
  Fn.All.apply (C.ownership.checked.mem r claimed).1 args

theorem permitted {r : Reservation} (claimed : r ∈ C.claims)
    (m : Method C.immutables) (mem : m ∈ C.entries) (args : Values m.params) :
    r.entry (Fn.apply m.body args) :=
  Fn.All.apply ((C.ownership.checked.mem r claimed).2.mem m mem) args

theorem separate_slots {i j : Nat} (hi : i < C.claims.length) (hj : j < C.claims.length)
    (before : i < j) (single : C.claims[i].single = true ∨ C.claims[j].single = true)
    {a b : Placed} (placed : a ∈ C.layout.placed) (placed' : b ∈ C.layout.placed)
    (first : a.decl = C.claims[i].root) (second : b.decl = C.claims[j].root) :
    a.Apart b := by
  apply Classical.byContradiction
  intro overlap
  have same := C.layout.same_of_not_apart placed placed' overlap
  subst b
  have distinct := C.exclusive hi hj before single
  rw [← first, ← second] at distinct
  exact distinct.elim (fun e => e rfl) (fun e => e rfl)

end Omegyu.Contract
