import Omegyu.Evm.Resource.Depth

/-!
# Per-frame limits

The unit of an execution limit is gross gas before refunds. The total
form includes all descendants. The additive form charges actual child
consumption separately. Memory and stack are always local peaks in words.
With a passing control, omitting the transaction floor from the billed
ceiling broke `Receipt.budget`.
-/

namespace Omegyu.Evm.Gas

inductive GasLimit where
  | total (maximum : Nat)
  | plusCalls (maximum : Nat)
  deriving DecidableEq, Repr

namespace GasLimit

def eval : GasLimit → Nat → Nat
  | .total n, _ => n
  | .plusCalls n, child => n + child

/-- A mixed sequence is bounded by the sum of its constants plus
descendant costs. Two total bounds keep their stronger guarantee. -/
def seq : GasLimit → GasLimit → GasLimit
  | .total a, .total b => .total (a + b)
  | .total a, .plusCalls b | .plusCalls a, .total b
  | .plusCalls a, .plusCalls b => .plusCalls (a + b)

theorem seq_le (a b : GasLimit) (x y : Nat) :
    a.eval x + b.eval y ≤ (a.seq b).eval (x + y) := by
  cases a <;> cases b <;> simp only [seq, eval] <;> omega

end GasLimit

structure Budget where
  gas : GasLimit
  memory : Nat
  stack : Nat := 1024
  deriving DecidableEq, Repr

namespace Budget

variable {a b : Budget} {xs ys : History} {d n : Nat}

/-- An execution charge, including the costs of all instructions
executed in the frame on failure paths. -/
def Holds (b : Budget) (d : Nat) (xs : History) : Prop :=
  xs.gross ≤ b.gas.eval (xs.children d).gross ∧
    (xs.usage d).memory ≤ b.memory ∧ (xs.usage d).stack ≤ b.stack

instance (b : Budget) (d : Nat) (xs : History) : Decidable (b.Holds d xs) := by
  unfold Holds
  infer_instance

theorem plusCalls {memory stack : Nat} :
    (Budget.mk (.plusCalls n) memory stack).Holds d xs ↔
      xs.usage d ≤ ⟨n, stack, memory⟩ := by
  have eq := History.split d xs
  simp only [Holds, GasLimit.eval, Bounds.le_iff, History.usage]
  omega

/-- Cashing out a local bound needs only a bound on the sum actually
spent by the children. A count of syntactic call sites is insufficient. -/
theorem total {memory stack cap : Nat}
    (own : (Budget.mk (.plusCalls n) memory stack).Holds d xs)
    (cost : (xs.children d).gross ≤ cap) :
    (Budget.mk (.total (n + cap)) memory stack).Holds d xs :=
  ⟨Nat.le_trans own.1 (Nat.add_le_add_left cost n), own.2⟩

def seq (a b : Budget) : Budget :=
  ⟨a.gas.seq b.gas, max a.memory b.memory, max a.stack b.stack⟩

theorem Holds.seq (x : a.Holds d xs) (y : b.Holds d ys) :
    (a.seq b).Holds d (xs ++ ys) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [History.gross_append, History.children_append, History.gross_append]
    exact Nat.le_trans (Nat.add_le_add x.1 y.1) (GasLimit.seq_le ..)
  all_goals
    simp only [Holds, History.usage, History.own_append, Budget.seq, History.peak_le,
      List.mem_append] at x y ⊢
    grind

/-- A protocol fallback for a frame with at most `cap` gas. Does
not imply that a frame will succeed within its grant. -/
def protocol (cap : Nat) : Budget := ⟨.total cap, Memory.capacity cap, 1024⟩

theorem universal {g left cap : Nat} (bill : Ledger g left 0) (le : g ≤ cap) (d : Nat) :
    (protocol cap).Holds d bill.events := by
  have bound := Bounds.universal bill le
  refine ⟨bound.1, History.peak_le.mpr ?_, History.peak_le.mpr ?_⟩
  · exact fun e mem => (bound.2 e (List.mem_filter.mp mem).1).2
  · exact fun e mem => (bound.2 e (List.mem_filter.mp mem).1).1

end Budget

namespace Receipt

variable {fork : Fork} {t : Envelope} (r : Receipt t fork)

/-- For a message call to bytecode, these are the caller's own costs.
For creation this counts only constructor instructions. -/
def own : Bounds := r.events.usage 0

/-- All charges outside root instructions. For creation this also
includes code deposit or a collision. -/
def otherGas : Nat := (r.events.children 0).gross

theorem gross_split : r.gross = t.intrinsic fork + r.own.gas + r.otherGas := by
  unfold gross own otherGas History.usage
  rw [History.split 0 r.events, Nat.add_assoc]

theorem settlement :
    r.gasUsed = max (fork.fees.floor t) (t.intrinsic fork + r.own.gas + r.otherGas - r.refund) := by
  rw [gasUsed, gross_split]

/-- Upper bound on billed gas for a budget covering the root events.
The transaction floor can exceed the sum of intrinsic and execution gas.
An open budget includes the actual charges outside the root frame. -/
def ceiling (b : Budget) : Nat :=
  max (fork.fees.floor t) (t.intrinsic fork + b.gas.eval r.otherGas)

theorem budget {b : Budget} (ok : b.Holds 0 r.events) :
    r.gasUsed ≤ r.ceiling b ∧
      r.own.memory ≤ b.memory ∧ r.own.stack ≤ b.stack := by
  refine ⟨?_, ok.2⟩
  unfold ceiling gasUsed gross
  have h : r.events.gross ≤ b.gas.eval r.otherGas := ok.1
  omega

end Receipt

end Omegyu.Evm.Gas
