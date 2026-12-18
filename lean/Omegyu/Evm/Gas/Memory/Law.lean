import Omegyu.Evm.Law.Bounds.Step

/-!
# Exact memory charges for decoded bytecode

A quote covers precisely the least expansion, regardless of range
order and overlap. A caller pays for its reply buffer even when the
callee returns fewer bytes. An exceptional halt burns the remaining
gas separately.
-/

namespace Omegyu.Evm.Gas

/-- Gas bounds memory in a metered frame. The operand stack still
has the protocol limit of 1024 words. -/
def limits : Limits := { memory := none, stack := some 1024 }

namespace Memory

variable {b n : Nat} {rs : List (Nat × Nat)}

theorem price_le {m : Nat} : price n ≤ price m ↔ n ≤ m := by
  refine ⟨fun le => ?_, monotone⟩
  apply Nat.le_of_not_gt
  intro gt
  have weak := Nat.le_of_lt gt
  have : m * m / 512 ≤ n * n / 512 := Nat.div_le_div_right (Nat.mul_le_mul weak weak)
  unfold price at le
  omega

/-- A gas budget covers the expansion exactly when it covers some
allocation large enough for every nonempty range. -/
theorem Expansion.fits (q : Expansion b rs) (gas : Nat) :
    q.gas ≤ gas ↔ ∃ n, b ≤ 32 * n ∧ (∀ r ∈ rs, r.2 ≠ 0 → r.1 + r.2 ≤ 32 * n) ∧
      price n ≤ price (words b) + gas := by
  constructor
  · intro ok
    obtain ⟨old, room⟩ := (q.least q.size).mp (Nat.le_refl _)
    exact ⟨_, old, room, by rw [← q.paid]; omega⟩
  · rintro ⟨n, old, room, pay⟩
    have cost := monotone ((q.least n).mpr ⟨old, room⟩)
    rw [← q.paid] at cost
    omega

/-- With a fixed starting allocation, segmentation of the same requests
between instructions has no effect on the total expansion charge. -/
theorem Expansion.append {ss : List (Nat × Nat)} (q : Expansion b rs)
    (next : Expansion (32 * q.size) ss) (all : Expansion b (rs ++ ss)) :
    next.size = all.size ∧ q.gas + next.gas = all.gas := by
  have same (n : Nat) : next.size ≤ n ↔ all.size ≤ n := by
    rw [next.least, all.least]
    have eq : 32 * q.size ≤ 32 * n ↔ q.size ≤ n := by omega
    rw [eq, q.least]
    simp [List.mem_append, or_imp, forall_and, and_assoc]
  have eq := Nat.le_antisymm ((same _).mpr (Nat.le_refl _)) ((same _).mp (Nat.le_refl _))
  have cost := next.paid
  rw [eq, show words (32 * q.size) = q.size by unfold words; omega] at cost
  exact ⟨eq, by have := q.paid; have := all.paid; omega⟩

theorem Expansion.free (q : Expansion b rs) :
    q.gas = 0 ↔ ∀ r ∈ rs, r.2 ≠ 0 → r.1 + r.2 ≤ 32 * words b := by
  have bound : b ≤ 32 * words b := by unfold words; omega
  have le := q.least (words b)
  rw [and_iff_right bound, ← price_le, ← q.paid] at le
  rw [← le]
  omega

/-- All successors, including every possible child response, see
exactly the expansion that the parent paid for. -/
def Charged (before gas : Nat) : Step → Prop
  | .next g => price (words before) + gas = price (words g.memory.bytes.size)
  | .call sub => ∀ o w,
      price (words before) + gas = price (words (sub.resume o w).memory.bytes.size)
  | .halt _ => True

theorem charged (f : Frame) (height : f.stack.length ≤ 1024) :
    Charged f.memory.bytes.size (quote f.memory.bytes.size f.requests).gas (step f limits) := by
  have inside : f.Within limits := by
    constructor
    · simpa [Limits.Holds, limits] using height
    · simp [Limits.Stores, limits]
  have check := step_checked inside
  generalize step f limits = s at check ⊢
  generalize step f .unbounded = u at check
  have paid : price (words f.memory.bytes.size) + (quote f.memory.bytes.size f.requests).gas =
      price (words (expand f.memory.bytes.size f.requests)) :=
    (quote f.memory.bytes.size f.requests).paid
  cases check with
  | memory | stack => trivial
  | ok _ valid =>
    cases valid with
    | halt => trivial
    | next _ size => simp only [Charged, size, paid]
    | call _ size => simp only [Charged, size, paid, forall_const]

end Memory
end Omegyu.Evm.Gas
