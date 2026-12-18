import Omegyu.Evm.Prague.Price.Law
import Omegyu.Evm.Prague.Memory

/-!
# Exact intervals, active memory and expansion cost
-/

namespace Omegyu.Evm.Prague

open Gas

theorem high_le {b n : Nat} {rs : List (Nat × Nat)} :
    high b rs ≤ n ↔ b ≤ n ∧ ∀ r ∈ rs, r.2 ≠ 0 → r.1 + r.2 ≤ n := by
  induction rs with
  | nil => simp [high]
  | cons r rs ih =>
    change max (endOf r) (high b rs) ≤ _ ↔ _
    rw [show ∀ a c : Nat, max a c ≤ n ↔ a ≤ n ∧ c ≤ n by intros; omega, ih]
    simp [endOf]
    split <;> grind

private theorem plan (op : Op) (msg : Message) (block : Block) (s : Scene)
    (args rest : List U256) (h : args.length = op.takes) :
    (op.plan msg block s args).ranges =
      ranges (category op.opcode.toNat) (word (args ++ rest)) msg.static s.returndata.size := by
  cases op
  all_goals try first | rw [push] | rw [dup] | rw [swap] | rw [log]
  all_goals try rfl
  all_goals dsimp only [Op.plan]
  all_goals try (split <;> rfl; done)
  all_goals
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, tail⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [Op.takes] at h <;> try omega
  all_goals
    try subst tail
    simp [Op.opcode, category, ranges, word, Plan.ranges, Memory.range, interval]
  all_goals
    repeat' first | rfl | split
    all_goals first | omega | grind

def accessesOf (f : Frame) :=
  ranges (classOf f) (word f.stack) f.msg.static f.returndata.size

theorem requested (f : Frame) (h : Ready f) : f.requests = accessesOf f := by
  let op := opcode f
  have planEq := plan op f.msg f.block f.toScene
    (f.stack.take op.takes) (f.stack.drop op.takes) (by
      rw [List.length_take, Nat.min_eq_left h])
  rw [List.take_append_drop] at planEq
  unfold accessesOf classOf
  rw [← (decoded f).1]
  unfold Frame.requests
  change (match op.kind with
    | .operation => op.requests f
    | _ => []) = ranges (category op.opcode.toNat) _ _ _
  have ready : op.takes ≤ f.stack.length := h
  cases hk : op.kind with
  | operation =>
    simp only [Op.requests, operands?, ready, ↓reduceIte]
    exact planEq
  | _ =>
    generalize hx : op = o at hk ⊢
    cases o <;> simp [Op.kind] at hk
    all_goals try first | rw [dup] | rw [swap]
    all_goals rfl

def peakBytes (f : Frame) := high f.memory.bytes.size (accessesOf f)

variable {w : World} {j : Journal} {f : Frame}

theorem allocation (q : Quote w j f) :
    q.expansion.size = (peakBytes f + 31) / 32 := by
  have same (n : Nat) : q.expansion.size ≤ n ↔ (peakBytes f + 31) / 32 ≤ n := by
    rw [q.expansion.least, show Instructions.prague.decode = Op.decode from rfl,
      show Instructions.prague.plan = Op.plan from rfl, requested f q.ready, ← high_le, peakBytes]
    omega
  exact Nat.le_antisymm ((same _).mpr (Nat.le_refl _)) ((same _).mp (Nat.le_refl _))

theorem expansion (q : Quote w j f) :
    cost f.memory.bytes.size + q.expansion.gas = cost (peakBytes f) := by
  have paid := q.expansion.paid
  rw [allocation] at paid
  simpa [cost, Gas.Memory.price, words, Nat.pow_two] using paid

end Omegyu.Evm.Prague
