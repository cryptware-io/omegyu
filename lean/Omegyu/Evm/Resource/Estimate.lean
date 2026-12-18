import Omegyu.Evm.Resource.Budget

/-!
# Composing resource bounds

Add instruction work, take the high water mark of memory and pay its
price once. An absent child ceiling still permits a proof of local work.
On exceptional termination the local bound must have at least one unit
of slack. This strengthens a spending bound into a funding guarantee.
-/

namespace Omegyu.Evm.Gas

structure Estimate where
  work : Nat := 0
  stack : Nat := 0
  memory : Nat := 0
  calls : Option Nat := some 0
  /-- A zero grant can still reach a child. Track that separately. -/
  invokes : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Estimate

variable {a b : Estimate} {xs ys : History} {before d pc height size cost : Nat} {bad : Bool}

def seq (a b : Estimate) : Estimate :=
  ⟨a.work + b.work, max a.stack b.stack, max a.memory b.memory,
    a.calls.bind fun x => b.calls.map (x + ·), a.invokes || b.invokes⟩

def join (a b : Estimate) : Estimate :=
  ⟨max a.work b.work, max a.stack b.stack, max a.memory b.memory,
    a.calls.bind fun x => b.calls.map (max x), a.invokes || b.invokes⟩

def localGas (a : Estimate) : Nat := a.work + Memory.price a.memory

def totalGas (a : Estimate) : Option Nat := a.calls.map (a.localGas + ·)

/-- Convert a bound into the strongest available form by default. -/
def budget (a : Estimate) : Budget :=
  ⟨match a.totalGas with | some n => .total n | none => .plusCalls a.localGas,
    a.memory, a.stack⟩

def Fits (a : Estimate) (b : Budget) : Prop :=
  a.stack ≤ b.stack ∧ a.memory ≤ b.memory ∧
    match b.gas with
    | .plusCalls n => a.localGas ≤ n
    | .total n => ∃ k, a.totalGas = some k ∧ k ≤ n

def permits (a : Estimate) (b : Budget) : Bool :=
  a.stack ≤ b.stack && a.memory ≤ b.memory &&
    match b.gas with
    | .plusCalls n => decide (a.localGas ≤ n)
    | .total n => a.totalGas.any (· ≤ n)

theorem permits_iff {b : Budget} : a.permits b ↔ a.Fits b := by
  unfold permits Fits
  cases b.gas <;> cases a.totalGas <;> simp [and_assoc]

theorem fits_budget (a : Estimate) : a.Fits a.budget := by
  unfold Fits budget
  cases a.totalGas <;> simp

def Allows (a : Estimate) (n : Nat) : Prop := ∀ k, a.calls = some k → n ≤ k

theorem Allows.seq {x y : Nat} (left : a.Allows x) (right : b.Allows y) :
    (a.seq b).Allows (x + y) := by
  intro k eq
  cases l : a.calls <;> cases r : b.calls <;> simp [Estimate.seq, l, r] at eq
  subst k
  exact Nat.add_le_add (left _ l) (right _ r)

theorem free (a : Estimate) : a.Allows 0 := fun _ _ => Nat.zero_le _

/-- The invariant of an execution fragment. The initial allocation
is already paid for. Only additional expansion is charged here. -/
structure Covers (a : Estimate) (before d : Nat) (xs : History) (bad : Bool) : Prop where
  debit : (xs.own d).gross + bad.toNat + Memory.price before ≤
    a.work + Memory.price (max before a.memory)
  calls : a.Allows (xs.children d).gross
  peak : ∀ e ∈ xs.own d, e.height ≤ a.stack ∧ e.size ≤ max before a.memory

theorem Covers.join_left (x : a.Covers before d xs bad) (b : Estimate) :
    (a.join b).Covers before d xs bad := by
  constructor
  · exact Nat.le_trans x.debit (Nat.add_le_add (Nat.le_max_left _ _) (Memory.monotone
      (by simp only [join]; omega)))
  · intro k eq
    cases l : a.calls <;> cases r : b.calls <;> simp [join, l, r] at eq
    subst k
    exact Nat.le_trans (x.calls _ l) (Nat.le_max_left _ _)
  · intro e mem
    have := x.peak e mem
    simp only [join]
    omega

theorem Covers.join_right (y : b.Covers before d xs bad) (a : Estimate) :
    (a.join b).Covers before d xs bad := by
  have comm : a.join b = b.join a := by
    cases l : a.calls <;> cases r : b.calls <;> simp [join, l, r, Nat.max_comm, Bool.or_comm]
  rw [comm]
  exact y.join_left _

theorem empty (a : Estimate) : a.Covers before d [] false := by
  refine ⟨?_, a.free, by simp [History.own]⟩
  change 0 + 0 + Memory.price before ≤ _
  have := Memory.monotone (Nat.le_max_left before a.memory)
  omega

/-- An instruction, any child bill, then the resumed caller. The
intermediate memory prices cancel exactly. -/
theorem prepend {child : History} (stack : height ≤ a.stack) (mem : size ≤ max before a.memory)
    (bill : cost + Memory.price before ≤ a.work + Memory.price size)
    (separate : child.own d = []) (spent : a.Allows (child.children d).gross)
    (rest : b.Covers size d xs bad) :
    (a.seq b).Covers before d (.instruction d pc height size cost :: (child ++ xs)) bad := by
  constructor
  · rw [History.own_cons, History.own_append, separate, List.nil_append]
    change cost + (xs.own d).gross + _ + _ ≤ _
    have le : max size b.memory ≤ max before (a.seq b).memory := by simp only [seq]; omega
    have := Memory.monotone le
    have work := rest.debit
    change _ ≤ a.work + b.work + _
    omega
  · rw [History.children_cons, History.children_append, History.gross_append]
    exact spent.seq rest.calls
  · rw [History.own_cons, History.own_append, separate, List.nil_append]
    intro e membership
    rcases List.mem_cons.mp membership with rfl | later
    · simp only [Event.height, Event.size, seq]
      omega
    · have := rest.peak e later
      simp only [seq]
      omega

theorem burn (stack : height ≤ a.stack)
    (short : cost + Memory.price before < a.work + Memory.price (max before a.memory)) :
    (a.seq b).Covers before d [.instruction d pc height before cost] true := by
  constructor
  · rw [History.own_cons]
    change cost + 0 + 1 + Memory.price before ≤ a.work + b.work + _
    have le : max before a.memory ≤ max before (a.seq b).memory := by simp only [seq]; omega
    have := Memory.monotone le
    omega
  · rw [History.children_cons]
    exact free _
  · simp [History.own, Event.atDepth, Event.height, Event.size, seq]
    omega

/-- A checked total can fund the caller without knowing anything else
about child consumption. An additive target charges just the actual bill. -/
theorem Covers.required {limit : Budget} (x : a.Covers 0 d xs bad) (fits : a.Fits limit) :
    a.localGas + (xs.children d).gross ≤ limit.gas.eval (xs.children d).gross := by
  have gas := fits.2.2
  cases h : limit.gas <;> rw [h] at gas <;> simp only [GasLimit.eval]
  · obtain ⟨k, eq, le⟩ := gas
    cases l : a.calls <;> simp [totalGas, l] at eq
    have := x.calls _ l
    omega
  · omega

theorem Covers.holds {limit : Budget} (x : a.Covers 0 d xs bad) (fits : a.Fits limit) :
    limit.Holds d xs := by
  have req := x.required fits
  obtain ⟨stack, mem, _⟩ := fits
  have charge : (xs.own d).gross ≤ a.localGas := by
    have := x.debit
    simp only [Nat.zero_max] at this
    unfold localGas
    omega
  constructor
  · rw [History.split d xs]
    exact Nat.le_trans (Nat.add_le_add_right charge _) req
  · have peaks (e) (h : e ∈ xs.own d) := x.peak e h
    simp only [Nat.zero_max] at peaks
    exact ⟨History.peak_le.mpr fun e h => Nat.le_trans (peaks e h).2 mem,
      History.peak_le.mpr fun e h => Nat.le_trans (peaks e h).1 stack⟩

theorem funded {g : Nat} {out : Answer g 0}
    (covers : a.Covers 0 d out.ledger.events (Fork.failed out.result))
    (enough : a.localGas + (out.ledger.events.children d).gross ≤ g) :
    Fork.failed out.result = false := by
  have bill := out.ledger.paid
  rw [History.split d] at bill
  have price := covers.debit
  simp only [Nat.zero_max, show Memory.price 0 = 0 from rfl, Nat.add_zero] at price
  unfold localGas at enough
  obtain ⟨left, result, ledger⟩ := out
  cases result <;> first | rfl | (simp only [Fork.failed, Bool.toNat_true] at *; omega)

end Estimate

end Omegyu.Evm.Gas
