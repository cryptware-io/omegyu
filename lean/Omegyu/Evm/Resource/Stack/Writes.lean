import Omegyu.Evm.Resource.Stack.Track
import Omegyu.Evm.Prague.Semantics.Law
import Omegyu.Logic.Bytes

/-!
# Frame memory outside the destination of an instruction

Treating MSTORE as a read broke `writes_sound`. The control passed.
-/

namespace Omegyu.Evm.Gas.Stack

open Prague (word)
open Prague.Semantics

/-- The affected interval is a ceiling. In particular, a short child
reply may write fewer bytes than the output window. -/
def Outside (before after : Evm.Memory) (dst len : U256) : Prop :=
  ∀ i, len = 0 ∨ i + 32 ≤ dst.toNat ∨ dst.toNat + len.toNat ≤ i →
    after.read i 32 = before.read i 32

private theorem window {m : Evm.Memory} {dst len : U256} {bs : ByteArray}
    (bound : bs.size ≤ (Evm.Memory.range dst len).2) :
    Outside m (m.write (Evm.Memory.range dst len).1 bs) dst len := by
  intro i far
  apply Evm.Memory.read_apart
  unfold Evm.Memory.range at bound ⊢
  split at bound <;> simp_all <;> omega

private def Continues (m : Evm.Memory) : Step → Prop
  | .next t => m = t.memory
  | .call sub => ∃ o w, m = (sub.resume o w).memory
  | .halt _ => False

private theorem continued {oracle : Oracle} {w d j f j' t}
    (after : Follows oracle w d j f j' t) :
    Continues t.memory (effect f referenceGas (opcode f)) := by
  rw [decode, ← instruction, ← agreement]
  cases after with
  | next stepEq =>
    change step f limits = _ at stepEq
    rw [stepEq]
    simp only [Continues, observe]; split <;> rfl
  | call stepEq =>
    change step f limits = _ at stepEq
    rw [stepEq]
    exact ⟨_, _, rfl⟩

private theorem output {m : Evm.Memory} {f : Frame} {operand to : U256} {kind : Convention}
    {xs : List U256} (ok : Continues m (Prague.Semantics.message f operand to kind xs)) :
    Outside f.memory m (word xs 2) (word xs 3) := by
  simp only [Prague.Semantics.message, pop, next, fault] at ok
  repeat' first | contradiction | split at ok
  all_goals simp only [Continues] at ok
  all_goals try contradiction
  all_goals first
    | subst m
    | obtain ⟨o, w, rfl⟩ := ok; cases o
  all_goals
    intro i apart
    try dsimp only [resume]
    rw [Evm.Memory.read_apart _ (by
      simp only [word, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some] at apart
      simp only [Evm.Memory.range, ByteArray.size_empty, ByteArray.size_extract]
      split <;> simp_all <;> omega), Evm.Memory.read_touch, Evm.Memory.read_touch]

inductive Write where
  | read
  | store
  | copy
  | output (index : Nat)
  | other

def writes : Op → Write
  | .keccak256 | .log _ => .read
  | .mstore => .store
  | .calldatacopy | .returndatacopy | .codecopy | .mcopy => .copy
  | .call | .callcode => .output 5
  | .delegatecall | .staticcall => .output 4
  | _ => .other

def EffectOn (f : Frame) (m : Evm.Memory) : Write → Prop
  | .read => ∀ i, m.read i 32 = f.memory.read i 32
  | .store => m = f.memory.write (word f.stack 0).toNat (word f.stack 1).toBytes
  | .copy => Outside f.memory m (word f.stack 0) (word f.stack 2)
  | .output n => Outside f.memory m (word f.stack n) (word f.stack (n+1))
  | .other => True

set_option maxHeartbeats 900000 in
theorem writes_sound {oracle : Oracle} {w d j f j' t op} (decoded : opcode f = op)
    (after : Follows oracle w d j f j' t) : EffectOn f t.memory (writes op) := by
  have follows := continued after
  rw [decoded] at follows
  cases op <;> try exact True.intro
  case keccak256 | log =>
    rcases hs : f.stack with _ | ⟨i, _ | ⟨n, xs⟩⟩ <;>
      simp only [effect, emit, hs, pop, write, next, fault] at follows
    all_goals try contradiction
    all_goals
      repeat' first | contradiction | split at follows
      simp only [Continues] at follows
      intro k
      rw [follows]
      exact Evm.Memory.read_touch ..
  case mstore =>
    rcases hs : f.stack with _ | ⟨i, _ | ⟨v, xs⟩⟩ <;>
      simp only [effect, hs, pop, next, fault] at follows
    all_goals try contradiction
    simp only [writes, EffectOn, hs]
    split at follows <;> first | contradiction | exact follows
  case calldatacopy | returndatacopy | codecopy =>
    rcases hs : f.stack with _ | ⟨i, _ | ⟨src, _ | ⟨n, xs⟩⟩⟩ <;>
      simp only [effect, copy, hs, pop, next, fault] at follows
    all_goals try contradiction
    all_goals
      split at follows <;> try contradiction
      split at follows <;> try contradiction
      simp only [Continues] at follows
      simp only [writes, EffectOn, hs]
      rw [follows]
      exact window (dst := i) (len := n) (by rw [slicePadded_size]; exact Nat.le_refl _)
  case mcopy =>
    rcases hs : f.stack with _ | ⟨i, _ | ⟨src, _ | ⟨n, xs⟩⟩⟩ <;>
      simp only [effect, hs, pop, next, fault] at follows
    all_goals try contradiction
    split at follows <;> try contradiction
    simp only [Continues] at follows
    simp only [writes, EffectOn, hs, follows]
    intro j apart
    split
    · rfl
    · rw [window (dst := i) (len := n) (by
        simp only [Evm.Memory.read, slicePadded_size, Evm.Memory.range, ite_eq_right (by assumption : n ≠ 0)]
        exact Nat.le_refl _) j apart, Evm.Memory.read_touch]
  case call | callcode =>
    rcases hs : f.stack with _ | ⟨k, _ | ⟨to, _ | ⟨v, xs⟩⟩⟩ <;>
      simp only [effect, hs, pop, fault] at follows
    all_goals try contradiction
    simp only [writes, EffectOn, hs]
    exact output follows
  case delegatecall | staticcall =>
    rcases hs : f.stack with _ | ⟨k, _ | ⟨to, xs⟩⟩ <;>
      simp only [effect, hs, pop, fault] at follows
    all_goals try contradiction
    simp only [writes, EffectOn, hs]
    exact output follows

end Omegyu.Evm.Gas.Stack
