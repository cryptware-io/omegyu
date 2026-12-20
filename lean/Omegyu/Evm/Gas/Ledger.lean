import Omegyu.Evm.Gas.Schedule.Law

/-!
# Composing gas and resource bounds

A frame owns its stack and memory. Gas is shared. A child receives
a grant out of the caller's remaining budget and can return unused gas.
Each measured instruction contributes one sample. A foreign answer
contributes just the known price of crossing that boundary.

Swapping the event projections broke `known_eq_total` and
`gross_eq_total`.
-/

namespace Omegyu.Evm.Gas

def cap (gas : Nat) : Nat := gas - gas / 64

def Action.forward (a : Action) (available : Nat) : Nat :=
  match a with
  | .call requested _ => min requested (cap available)
  | .create _ => cap available
  | .plain | .destroy _ => 0

/-- The caller has already paid the full value surcharge before the
63/64 rule applies. -/
structure Split (gas own : Nat) (a : Action) where
  grant : Nat
  held : Nat
  paid : own + grant + held = gas
  assigned : grant = a.forward (gas - (own + a.stipend)) + a.stipend

def splitGas (gas own : Nat) (a : Action) (ok : own + a.stipend ≤ gas) : Split gas own a :=
  let available := gas - (own + a.stipend)
  let sent := a.forward available
  { grant := sent + a.stipend
    held := available - sent
    paid := by
      have bound : sent ≤ available := by
        unfold sent Action.forward cap
        split <;> omega
      unfold available at *
      omega
    assigned := rfl }

/-- A price supplied by a foreign execution cannot exceed its budget. -/
structure External where
  target : Address
  grant : Nat
  used : Nat
  bound : used ≤ grant
  deriving Repr, DecidableEq

/-- Observations are in execution order. A sample reads the stack
before the instruction and memory after paid expansion. -/
inductive Event where
  | instruction (depth pc stack memory cost : Nat)
  | fee (cost : Nat)
  | external (charge : External)
  deriving Repr

namespace Event

def known : Event → Nat
  | .instruction _ _ _ _ cost | .fee cost => cost
  | .external _ => 0

def charge : Event → Nat
  | .external x => x.used
  | e => e.known

def foreign : Event → Option External
  | .external x => some x
  | _ => none

def height : Event → Nat
  | .instruction _ _ stack _ _ => stack
  | _ => 0

def size : Event → Nat
  | .instruction _ _ _ memory _ => memory
  | _ => 0

def atDepth (depth : Nat) : Event → Bool
  | .instruction d .. => d == depth
  | _ => false

end Event

abbrev History := List Event

namespace History

def known (xs : History) : Nat := (xs.map Event.known).sum
def gross (xs : History) : Nat := (xs.map Event.charge).sum
def external (xs : History) : List External := xs.filterMap Event.foreign
def peak (xs : History) (measure : Event → Nat) : Nat := (xs.map measure).foldr max 0

/-- Accumulate charges in constant stack space, even on long traces. -/
private def total (price : Event → Nat) (xs : History) : Nat :=
  xs.foldl (fun n e => n + price e) 0

private def totalKnown := total Event.known
private def totalGross := total Event.charge

@[csimp] private theorem known_eq_total : @known = @totalKnown := by
  funext xs
  rw [known, List.sum_eq_foldl, List.foldl_map]
  rfl

@[csimp] private theorem gross_eq_total : @gross = @totalGross := by
  funext xs
  rw [gross, List.sum_eq_foldl, List.foldl_map]
  rfl

theorem gross_append (xs ys : History) : gross (xs ++ ys) = gross xs + gross ys := by
  simp [gross]

theorem known_append (xs ys : History) : known (xs ++ ys) = known xs + known ys := by
  simp [known]

end History

/-- Resource context of a child frame. Keep the original call operands
and its entry journal so another evaluator can price the same call from
its own world. No result bytes or post-state are recorded. -/
structure Admission where
  op : Op
  requested : Option Nat
  msg : Message
  journal : Journal
  exhausted : Bool

/-- Direct children in execution order, including calls that rolled back.
A nested call consumes its own sequence, independent of its siblings. -/
inductive Subtrace where
  | child (gas : Nat) (entry : Admission) (nested : List Subtrace)

/-- A fragment can start in an already expanded frame. Starting a
separate call resets the allowance for pre-existing memory to zero. -/
structure Ledger (gas left start : Nat) where
  events : History
  children : List Subtrace := []
  paid : events.gross + left = gas
  stack : ∀ e ∈ events, e.height ≤ 1024
  memory : ∀ e ∈ events, Memory.price e.size ≤ Memory.price start + events.known

namespace Ledger

variable {g l n : Nat}

theorem remaining (b : Ledger g l n) : l ≤ g := by have := b.paid; omega

def empty (gas n : Nat) : Ledger gas gas n where
  events := []
  paid := Nat.zero_add _
  stack := by simp
  memory := by simp

def outside (target : Address) (h : l ≤ g) : Ledger g l 0 where
  events := [.external ⟨target, g, g - l, Nat.sub_le _ _⟩]
  paid := by simp [History.gross, Event.charge]; omega
  stack := by simp [Event.height]
  memory := by simp [Event.size, Memory.price]

def fee (h : l ≤ g) : Ledger g l 0 where
  events := [.fee (g - l)]
  paid := by simp [History.gross, Event.charge, Event.known]; omega
  stack := by simp [Event.height]
  memory := by simp [Event.size, Memory.price]

/-- Settle a final charge such as code deposit, or consume all unused
gas on an exceptional halt after running a constructor. -/
def finish {left : Nat} (b : Ledger g l n) (ok : left ≤ l) : Ledger g left n where
  children := b.children
  events := b.events ++ [.fee (l - left)]
  paid := by
    rw [History.gross_append]
    have := b.paid
    simp [History.gross, Event.charge, Event.known] at *
    omega
  stack := by
    intro e mem
    rcases List.mem_append.mp mem with mem | mem
    · exact b.stack e mem
    · simp at mem
      subst e
      exact Nat.zero_le _
  memory := by
    intro e mem
    rw [History.known_append]
    rcases List.mem_append.mp mem with mem | mem
    · have := b.memory e mem
      omega
    · simp at mem
      subst e
      simp [Event.size, Memory.price]

/-- Settle a child while keeping the parent's memory allocation. -/
def child {grant unused held : Nat} (sub : Ledger grant unused 0)
    (entry : Admission) (rest : Ledger (held + unused) l n) : Ledger (held + grant) l n where
  children := .child grant entry sub.children :: rest.children
  events := sub.events ++ rest.events
  paid := by rw [History.gross_append]; have := sub.paid; have := rest.paid; omega
  stack e mem := (List.mem_append.mp mem).elim (sub.stack e) (rest.stack e)
  memory := by
    intro e mem
    rw [History.known_append]
    rcases List.mem_append.mp mem with mem | mem
    · have h := sub.memory e mem
      rw [show Memory.price 0 = 0 from rfl] at h
      omega
    · have := rest.memory e mem
      omega

/-- Gas for this instruction includes any unused budget destroyed by
an exceptional halt. Its expansion must be covered locally. -/
def record {after size : Nat} (depth pc stack cost : Nat) (height : stack ≤ 1024)
    (covered : Memory.price size ≤ Memory.price n + cost)
    (balance : cost + after = g) (rest : Ledger after l size) : Ledger g l n where
  children := rest.children
  events := .instruction depth pc stack size cost :: rest.events
  paid := by
    change cost + rest.events.gross + l = g
    have := rest.paid
    omega
  stack := by
    intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact height
    · exact rest.stack e mem
  memory := by
    intro e mem
    change _ ≤ _ + (cost + rest.events.known)
    rcases List.mem_cons.mp mem with rfl | mem
    · change Memory.price size ≤ _
      omega
    · have := rest.memory e mem
      omega

end Ledger
end Omegyu.Evm.Gas
