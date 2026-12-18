import Omegyu.Evm.Gas.Transaction.Law

/-!
# Resource ceilings

Gas is a gross charge before refunds. Stack and memory are peaks in
words, including locally executed children. Foreign replies contribute
their actual gas and no instruction samples.
-/

namespace Omegyu.Evm.Gas

namespace Memory

/-- A bracket for the exact inverse. The proof travels with the answer.
The interval halves at every recursive step. -/
private def search (gas lo hi : Nat) (fits : price lo ≤ gas) (over : gas < price hi) :
    { n : Nat // price n ≤ gas ∧ gas < price (n + 1) } :=
  if more : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if ok : price mid ≤ gas then
      search gas mid hi ok over
    else
      search gas lo mid fits (Nat.lt_of_not_ge ok)
  else
    ⟨lo, fits, Nat.lt_of_lt_of_le over (monotone (by omega))⟩
termination_by hi - lo
decreasing_by all_goals omega

private def limit (gas : Nat) : { n : Nat // price n ≤ gas ∧ gas < price (n + 1) } :=
  search gas 0 (gas / 3 + 1) (Nat.zero_le _) (by unfold price; omega)

/-- The largest allocation that fits if all available gas goes to
memory expansion. This does not assume such an instruction exists. -/
def capacity (gas : Nat) : Nat := (limit gas).val

theorem affordable {n gas : Nat} : n ≤ capacity gas ↔ price n ≤ gas := by
  have lo : price (capacity gas) ≤ gas := (limit gas).property.1
  have hi : gas < price (capacity gas + 1) := (limit gas).property.2
  constructor
  · exact fun le => Nat.le_trans (monotone le) lo
  · intro ok
    have := price_le.mp (Nat.le_trans ok (Nat.le_of_lt hi))
    have ne : n ≠ capacity gas + 1 := by intro eq; rw [eq] at ok; omega
    omega

theorem capacity_le {gas n : Nat} : capacity gas ≤ n ↔ gas < price (n + 1) := by
  have := affordable (gas := gas) (n := n + 1)
  omega

end Memory

/-- Absolute ceilings. Gas adds across successive fragments, peak
space takes the maximum. A branch chooses one alternative. -/
structure Bounds where
  gas : Nat
  stack : Nat
  memory : Nat
  deriving Repr, DecidableEq

namespace Bounds

variable {a b c : Bounds} {xs ys : History}

instance : LE Bounds where
  le a b := a.gas ≤ b.gas ∧ a.stack ≤ b.stack ∧ a.memory ≤ b.memory

instance (a b : Bounds) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.gas ≤ b.gas ∧ a.stack ≤ b.stack ∧ a.memory ≤ b.memory))

def seq (a b : Bounds) : Bounds :=
  ⟨a.gas + b.gas, max a.stack b.stack, max a.memory b.memory⟩

def join (a b : Bounds) : Bounds :=
  ⟨max a.gas b.gas, max a.stack b.stack, max a.memory b.memory⟩

def meet (a b : Bounds) : Bounds :=
  ⟨min a.gas b.gas, min a.stack b.stack, min a.memory b.memory⟩

def Covers (b : Bounds) (xs : History) : Prop :=
  xs.gross ≤ b.gas ∧ ∀ e ∈ xs, e.height ≤ b.stack ∧ e.size ≤ b.memory

theorem peaks : b.Covers xs ↔
    xs.gross ≤ b.gas ∧ xs.peak Event.height ≤ b.stack ∧ xs.peak Event.size ≤ b.memory := by
  simp only [Covers, History.peak_le]
  grind

theorem Covers.weaken (h : a.Covers xs) (le : a ≤ b) : b.Covers xs :=
  ⟨Nat.le_trans h.1 le.1, fun e mem =>
    ⟨Nat.le_trans (h.2 e mem).1 le.2.1, Nat.le_trans (h.2 e mem).2 le.2.2⟩⟩

theorem le_iff : a ≤ b ↔ a.gas ≤ b.gas ∧ a.stack ≤ b.stack ∧ a.memory ≤ b.memory := Iff.rfl

theorem join_le : a.join b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  simp only [le_iff, join]
  omega

theorem covers_meet : (a.meet b).Covers xs ↔ a.Covers xs ∧ b.Covers xs := by
  simp only [peaks, meet]
  omega

theorem Covers.seq (x : a.Covers xs) (y : b.Covers ys) : (a.seq b).Covers (xs ++ ys) := by
  refine ⟨by rw [History.gross_append]; exact Nat.add_le_add x.1 y.1, ?_⟩
  intro e mem
  rcases List.mem_append.mp mem with left | right
  · exact ⟨Nat.le_trans (x.2 e left).1 (Nat.le_max_left _ _), Nat.le_trans (x.2 e left).2 (Nat.le_max_left _ _)⟩
  · exact ⟨Nat.le_trans (y.2 e right).1 (Nat.le_max_right _ _), Nat.le_trans (y.2 e right).2 (Nat.le_max_right _ _)⟩

/-- Protocol ceilings apply even to exceptional halts and unbounded
loops. They are independent of the instruction stream. -/
def protocol (gas : Nat) : Bounds := ⟨gas, 1024, Memory.capacity gas⟩

theorem universal {grant left gas : Nat} (bill : Ledger grant left 0) (le : grant ≤ gas) :
    (protocol gas).Covers bill.events := by
  have used := bill.paid
  exact peaks.mpr ⟨by change bill.events.gross ≤ gas; omega, bill.bounds.1,
    Memory.affordable.mpr (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) bill.budget) le)⟩

end Bounds

end Omegyu.Evm.Gas
