import Omegyu.Evm.Resource.Bounds

/-!
# Resource accounting for a single frame

A history here starts at the first instruction of the frame and ends
before a possible deposit of its own code. Child histories include the
full cost of any creations. A nested interpreter and a foreign oracle
are charged on the same side of the split.
-/

namespace Omegyu.Evm.Gas.History

variable {xs ys : History} {d : Nat}

/-- Instructions in this frame, including the local part of CALL. -/
def own (d : Nat) (xs : History) : History := xs.filter (·.atDepth d)

/-- Everything outside the frame in this execution subtree. -/
def children (d : Nat) (xs : History) : History := xs.filter (!·.atDepth d)

def usage (d : Nat) (xs : History) : Bounds :=
  let here := xs.own d
  ⟨here.gross, here.peak Event.height, here.peak Event.size⟩

theorem split (d : Nat) (xs : History) :
    xs.gross = (xs.own d).gross + (xs.children d).gross := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    cases h : e.atDepth d <;> simp [gross, own, children, h] at * <;> omega

theorem own_append : (xs ++ ys).own d = xs.own d ++ ys.own d := by
  apply List.filter_append

theorem children_append :
    (xs ++ ys).children d = xs.children d ++ ys.children d := by
  apply List.filter_append

theorem own_cons {pc count size fee : Nat} :
    own d (.instruction d pc count size fee :: xs) =
      .instruction d pc count size fee :: xs.own d := by simp [own, Event.atDepth]

theorem children_cons {pc count size fee : Nat} :
    children d (.instruction d pc count size fee :: xs) = xs.children d := by
  simp [children, Event.atDepth]

theorem usage_le {b : Bounds} : xs.usage d ≤ b ↔ b.Covers (xs.own d) :=
  Bounds.peaks.symm

/-- No instruction ran in a frame shallower than the starting one. -/
def Within (d : Nat) (xs : History) : Prop :=
  ∀ k, k < d → xs.own k = []

theorem Within.append (x : xs.Within d) (y : ys.Within d) : (xs ++ ys).Within d := by
  intro k lt
  rw [own_append, x k lt, y k lt, List.nil_append]

theorem Within.weaken {k : Nat} (x : xs.Within d) (le : k ≤ d) : xs.Within k :=
  fun _ lt => x _ (Nat.lt_of_lt_of_le lt le)

theorem Within.cons {pc count size fee : Nat} (x : xs.Within d) :
    Within d (.instruction d pc count size fee :: xs) := by
  intro k lt
  simpa [own, Event.atDepth, Nat.ne_of_gt lt] using x k lt

theorem Within.charge (x : xs.Within (d + 1)) : (xs.children d).gross = xs.gross := by
  have eq := split d xs
  rw [x d (Nat.lt_succ_self _)] at eq
  exact (Nat.zero_add _).symm.trans eq.symm

theorem empty (d : Nat) : Within d [] := fun _ _ => rfl

theorem fee (d n : Nat) : Within d [.fee n] := fun _ _ => rfl

theorem reply (d : Nat) (b : External) : Within d [.external b] := fun _ _ => rfl

/-- A code deposit is a fee, so it leaves the local instruction
charges and peaks unchanged at every depth. -/
theorem usage_deposit {g : Nat} (body : Answer g 0) (fork : Fork) (d : Nat) :
    (body.deposit fork).ledger.events.usage d = body.ledger.events.usage d := by
  have branch (a b : Answer g 0) (p : Prop) [Decidable p] :
      (if p then a else b).ledger.events.usage d =
        if p then a.ledger.events.usage d else b.ledger.events.usage d := by
    by_cases h : p
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  obtain ⟨_, exit, ledger⟩ := body
  cases exit <;> simp only [Answer.deposit, branch]
  simp [Ledger.finish, usage, own, Event.atDepth]

end Omegyu.Evm.Gas.History
