import Omegyu.Evm.Gas.Schedule.Law

/-!
# Safety of the Prague instruction set
-/

namespace Omegyu.Evm.Gas

def active (f : Frame) : Nat := words f.memory.bytes.size

abbrev Height (f : Frame) := f.stack.length ≤ 1024

variable {f t : Frame} {w : World} {j : Journal} {g : Nat}

theorem Height.inside (h : Height f) : f.Within limits := by
  constructor
  · simpa [Limits.Holds, limits] using h
  · simp [Limits.Stores, limits]

def MemoryAfter (n : Nat) : Step → Prop
  | .halt _ => True
  | .next t => active t = n
  | .call sub => ∀ o u, active (sub.resume o u) = n

/-- Every possible continuation respects the stack limit and has
paid exactly for the memory it actually sees. -/
def Successors (f : Frame) (cost : Nat) : Step → Prop
  | .halt _ => True
  | .next t => Height t ∧ Memory.price (active f) + cost = Memory.price (active t)
  | .call sub => ∀ o u, Height (sub.resume o u) ∧
      Memory.price (active f) + cost = Memory.price (active (sub.resume o u))

theorem Quote.successors (q : Quote w j f) (h : Height f) :
    Successors f q.expansion.gas (step f limits) := by
  have checked := step_checked (h.inside)
  have size : q.expansion.size = words (Memory.expand f.memory.bytes.size f.requests) := by
    have eq (n : Nat) : q.expansion.size ≤ n ↔
        Memory.expand f.memory.bytes.size f.requests ≤ 32 * n :=
      (q.expansion.least n).trans Memory.expand_le.symm
    apply Nat.le_antisymm
    · rw [eq]; unfold words; omega
    · have := (eq _).mp (Nat.le_refl _)
      unfold words; omega
  have cost := q.expansion.paid
  rw [size] at cost
  generalize step f limits = s at checked ⊢
  generalize step f .unbounded = u at checked
  cases checked with
  | memory | stack => trivial
  | ok _ ok =>
    cases ok with
    | halt => trivial
    | next valid eq => exact ⟨valid.1 _ rfl, by unfold active; rw [eq]; exact cost⟩
    | call valid eq => exact fun o u => ⟨(valid o u).1 _ rfl, by unfold active; rw [eq]; exact cost⟩

end Omegyu.Evm.Gas
