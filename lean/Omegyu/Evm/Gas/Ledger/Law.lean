import Omegyu.Evm.Gas.Ledger

/-!
# Gas conservation and least sufficient resource bounds
-/

namespace Omegyu.Evm.Gas

namespace History

theorem decomposition (xs : History) :
    xs.gross = xs.known + (xs.external.map External.used).sum := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    cases e <;>
      simp [gross, known, external, List.filterMap_cons, Event.foreign, Event.charge, Event.known] at * <;>
      omega

theorem peak_le {xs : History} {m : Event → Nat} {n : Nat} :
    xs.peak m ≤ n ↔ ∀ e ∈ xs, m e ≤ n := by
  induction xs with
  | nil => simp [peak]
  | cons e xs ih =>
    change max (m e) (peak xs m) ≤ _ ↔ _
    simp [← ih]
    omega

theorem depth_le {xs : History} {m : Event → Nat} {n d : Nat} :
    peak (xs.filter (Event.atDepth d)) m ≤ n ↔
      ∀ e ∈ xs, e.atDepth d → m e ≤ n := by
  simp [peak_le]

end History

namespace Ledger

variable {g l n : Nat}

theorem equation (b : Ledger g l n) :
    g - l = b.events.known + (b.events.external.map External.used).sum := by
  rw [← History.decomposition]
  have := b.paid
  omega

theorem bounds (b : Ledger g l n) :
    b.events.peak Event.height ≤ 1024 ∧
    Memory.price (b.events.peak Event.size) ≤ Memory.price n + b.events.known := by
  refine ⟨History.peak_le.mpr b.stack, ?_⟩
  generalize h : Memory.price n + b.events.known = k
  have all := b.memory
  rw [h] at all
  clear h
  generalize b.events = xs at *
  induction xs with
  | nil => exact Nat.zero_le _
  | cons e xs ih =>
    change Memory.price (max e.size (History.peak xs Event.size)) ≤ _
    have head := all e (.head _)
    have tail := ih fun y hy => all y (.tail _ hy)
    rcases Nat.le_total e.size (History.peak xs Event.size) with le | le
    · rwa [Nat.max_eq_right le]
    · rwa [Nat.max_eq_left le]

theorem budget (b : Ledger g l 0) : Memory.price (b.events.peak Event.size) + l ≤ g := by
  have bound := b.bounds.2
  have cost := b.paid
  rw [History.decomposition] at cost
  rw [show Memory.price 0 = 0 from rfl] at bound
  omega

end Ledger

namespace Split

variable {g own : Nat} {a : Action}

theorem grant_lt (s : Split g own a) (pos : 0 < own) : s.grant < g := by have := s.paid; omega

theorem resume_lt (s : Split g own a) (pos : 0 < own) {left : Nat}
    (unused : left ≤ s.grant) : s.held + left < g := by have := s.paid; omega

theorem conservation (s : Split g own a) {left : Nat} (b : Ledger s.grant left 0) :
    g - (s.held + left) = own + b.events.gross := by
  have := s.paid
  have := b.paid
  omega

/-- The 63/64 cap is assessed after the whole value surcharge. Even
if the child consumes the full grant the caller keeps at least 1/64
of the post-charge budget, rounded down. -/
theorem reserve (s : Split g own a) : (g - (own + a.stipend)) / 64 ≤ s.held := by
  have bal := s.paid
  rw [s.assigned] at bal
  unfold Action.forward cap at bal
  split at bal <;> omega

theorem call {request : Nat} {value : Bool} (s : Split g own (.call request value))
    (n : Nat) : n + (if value then 2300 else 0) ≤ s.grant ↔
      n ≤ request ∧ n + (g - (own + (if value then 2300 else 0))) / 64 ≤
        g - (own + (if value then 2300 else 0)) := by
  rw [s.assigned]
  cases value <;> simp [Action.forward, Action.stipend, cap] <;> omega

end Split
end Omegyu.Evm.Gas
