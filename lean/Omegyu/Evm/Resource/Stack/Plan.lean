import Omegyu.Evm.Resource.Stack.Effect

/-!
# Simulation of the Prague instruction planner

Only the operands and the declared calldata observations are constrained.
In particular, unknown loads and hashes cover every memory and world.
-/

namespace Omegyu.Evm.Gas.Stack

open Prague (word)

private def topWords (xs : List U256) : Nat → List U256
  | 0 => []
  | n + 1 => word xs 0 :: topWords xs.tail n

private theorem operands {xs : List U256} {n : Nat} (ok : n ≤ xs.length) :
    xs.take n = topWords xs n := by
  induction n generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => simp at ok
    | cons x xs =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at ok
      exact congrArg (x :: ·) (ih ok)

private theorem atTail (xs : List U256) (n : Nat) :
    word xs.tail n = word xs (n+1) := by
  cases xs <;> rfl

private theorem size_word {n k : Nat} (h : n ≤ k) :
    (Value.reply k).Holds n (BitVec.ofNat 256 n) := by
  have le : (BitVec.ofNat 256 n).toNat ≤ n := Nat.mod_le _ _
  exact ⟨le, Nat.le_trans le h⟩

private theorem perform (rs : List (Nat × Nat)) (k : Unit → Effect) :
    limits.perform (.reach rs k) = k () := by
  simp [Limits.perform, limits, List.all_eq_true, Limits.allows]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem model {vs : Values} {s : Scene} {msg : Message} {b : Block} {xs : List U256}
    {op : Op} {input : Input} {limit : Nat} {c : Change}
    (h : Related s.returndata.size vs xs) (args : input.Holds msg)
    (reply : s.returndata.size ≤ limit) (ready : op.takes ≤ xs.length)
    (ok : change input limit vs op = some c) :
    Models s.returndata.size c
      (limits.perform (op.plan msg b s (xs.take op.takes))) := by
  rw [operands ready]
  have first := h.words 0
  have second := h.words 1
  have third := h.words 2
  cases op
  all_goals unfold change at ok
  all_goals dsimp only at ok
  all_goals try contradiction
  case returndatacopy =>
    split at ok <;> try contradiction
    rename_i check
    cases ok
    have safe := copyable_valid second third check
    simp only [Op.takes, topWords, atTail, Op.plan, gt_iff_lt, Nat.not_lt.mpr safe, ↓reduceIte, perform]
    (apply Models.skip; rfl)
  case call =>
    split at ok <;> try contradiction
    rename_i allows
    have safe : ¬(msg.static ∧ word xs 2 ≠ 0) := by
      rintro ⟨st, ne⟩
      apply allows
      refine ⟨by cases e : input.allowStatic <;> first | rfl | simp [args.writable e] at st, ?_⟩
      intro zero
      exact ne (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero (zero ▸ third.upper)))
    cases ok
    simp only [Op.takes, topWords, atTail, Op.plan, safe, ↓reduceIte, perform]
    split <;> first | exact .refused rfl | exact Models.message _ _ _ _ _
  all_goals try
    split at ok <;> try contradiction
    rename_i allowed
    have write := args.writable (Bool.eq_false_iff.mpr allowed)
  all_goals cases ok
  all_goals simp only [Op.takes, topWords, atTail]
  all_goals first
    | exact .push rfl (Value.unknown ..)
    | exact .push rfl (args.size _)
    | exact .push rfl (args.read first)
    | exact .push rfl (size_word reply)
    | exact .push rfl (first.lt second)
    | exact .push rfl (second.lt first)
    | exact .push rfl (first.shr second)
    | exact .push rfl first.iszero
    | exact .push rfl (first.shl second)
    | exact .push rfl (first.mask second)
    | exact .push rfl (first.bitor second)
    | exact .push rfl (first.bitxor second)
    | exact .push rfl (first.equal second)
    | exact .push rfl (first.add second)
    | exact .push rfl (first.sub second)
    | exact .push rfl (first.mul second)
    | exact .push rfl (first.binary second _)
    | exact .push rfl (first.unary _)
    | exact .push rfl (Eq.refl _)
    | (apply Models.skip; rfl)
    | exact .returned _
    | exact .reverted _
    | exact Models.message _ _ _ _ _
    | skip
  all_goals first
    | simp only [Op.plan, write, Bool.false_eq_true, ↓reduceIte, perform]
    | simp only [Op.plan, perform]
  all_goals first
    | (apply Models.skip; rfl)
    | (apply Models.push; rfl; exact Value.unknown ..)
    | exact .returned _
    | exact .reverted _
    | exact Models.message _ _ _ _ _
    | split <;> first | (apply Models.skip; rfl) | exact .refused rfl | exact Models.message _ _ _ _ _

end Omegyu.Evm.Gas.Stack
