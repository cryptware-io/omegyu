import Omegyu.Evm.Machine

/-!
# Prague memory expansion

Offsets and lengths on the stack are unsigned words. Their sum is a
natural number. Even an access whose end is above 2^256 must be paid
for before its effect can allocate memory.
-/

namespace Omegyu.Evm

def Plan.ranges : Plan → List (Nat × Nat)
  | .fault _ => []
  | .reach rs _ => rs

def Op.requests (op : Op) (f : Frame) (plan : Frame.Planner := Op.plan) : List (Nat × Nat) :=
  match operands? op.takes f.stack with
  | some (args, _) => (plan op f.msg f.block f.toScene args).ranges
  | none => []

/-- Ranges requested by the instruction before its effect runs. -/
def Frame.requests (f : Frame) (decode : Decoder := Op.decode) (plan : Frame.Planner := Op.plan) :
    List (Nat × Nat) :=
  let op := decode f.msg.code f.pc
  match op.kind with
  | .operation => op.requests f plan
  | _ => []

namespace Gas

def words (bytes : Nat) : Nat := (bytes + 31) / 32

namespace Memory

/-- Total price to reach this number of active words from empty memory. -/
def price (n : Nat) : Nat := 3 * n + n * n / 512

def grow (bytes : Nat) (r : Nat × Nat) : Nat :=
  if r.2 = 0 then bytes else max bytes (words (r.1 + r.2) * 32)

def expand (bytes : Nat) (rs : List (Nat × Nat)) : Nat := rs.foldl grow bytes

theorem grow_le {b : Nat} {r : Nat × Nat} {n : Nat} :
    grow b r ≤ 32 * n ↔ b ≤ 32 * n ∧ (r.2 ≠ 0 → r.1 + r.2 ≤ 32 * n) := by
  unfold grow words
  split <;> omega

/-- Any number of ranges uses the smallest word allocation that
covers every nonempty access and preserves the old memory. -/
theorem expand_le {b : Nat} {rs : List (Nat × Nat)} {n : Nat} :
    expand b rs ≤ 32 * n ↔ b ≤ 32 * n ∧ ∀ r ∈ rs, r.2 ≠ 0 → r.1 + r.2 ≤ 32 * n := by
  induction rs generalizing b with
  | nil => simp [expand]
  | cons r rs ih =>
    change expand (grow b r) rs ≤ _ ↔ _
    rw [ih, grow_le]
    simp [and_assoc]

theorem increasing (b : Nat) (rs : List (Nat × Nat)) : b ≤ expand b rs := by
  induction rs generalizing b with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    apply Nat.le_trans _ (ih (grow b r))
    unfold grow
    split <;> omega

theorem monotone {n m : Nat} (h : n ≤ m) : price n ≤ price m :=
  Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.div_le_div_right (Nat.mul_le_mul h h))

/-- An expansion certifies the exact new size in words and the
incremental debit. It can be constructed from a closed form as well
as by traversing ranges in any order. -/
structure Expansion (bytes : Nat) (rs : List (Nat × Nat)) where
  size : Nat
  gas : Nat
  least : ∀ n, size ≤ n ↔ bytes ≤ 32 * n ∧ ∀ r ∈ rs, r.2 ≠ 0 → r.1 + r.2 ≤ 32 * n
  paid : price (words bytes) + gas = price size

def quote (bytes : Nat) (rs : List (Nat × Nat)) : Expansion bytes rs where
  size := words (expand bytes rs)
  gas := price (words (expand bytes rs)) - price (words bytes)
  least n := by rw [← expand_le]; unfold words; omega
  paid := Nat.add_sub_of_le (monotone (by have := increasing bytes rs; unfold words; omega))

end Memory
end Gas
end Omegyu.Evm
