import Omegyu.Evm.Resource.Boundary
import Omegyu.Evm.Resource.Stack.Reply

/-!
# Return buffers along a metered path

A caller starts with an empty buffer. Ordinary instructions cannot grow
it. A completed child can expose at most its visible output, including
revert data. A refusal exposes no bytes.
-/

namespace Omegyu.Evm.Gas

/-- A subtree bill and the maximum number of 32-byte words exposed
to its parent. A foreign reply need not have local memory samples. -/
structure CallBound where
  total : Bounds
  reply : Nat
  deriving Repr, DecidableEq

def CallBound.Holds (b : CallBound) (xs : History) (o : Outcome) : Prop :=
  b.total.Covers xs ∧ o.outputSize ≤ 32 * b.reply

/-- Count child work once, even when a child has descendants of its own. -/
def Bounds.repeatCalls (a : Bounds) (n : Nat) : Bounds :=
  ⟨n * a.gas, a.stack, a.memory⟩

namespace Replay

open Prague.Semantics

private def Buffer (f : Frame) : Step → Prop
  | .halt _ => True
  | .next t => t.returndata.size ≤ f.returndata.size
  | .call sub => ∀ o w, (sub.resume o w).returndata.size ≤ o.outputSize

set_option maxHeartbeats 2000000 in
private theorem buffer (f : Frame) : Buffer f (Evm.step f limits) := by
  rw [agreement, instruction]
  generalize read f = op
  cases op <;>
    simp only [effect, one, two, modular, push, write, jumpTo, copy, viewBytes, emit,
      Prague.Semantics.message, create, next, pop, fault]
  all_goals repeat' first
    | exact True.intro
    | exact Nat.le_refl _
    | exact Nat.zero_le _
    | (intro o w; cases o <;> first | exact Nat.le_refl _ | exact Nat.zero_le _)
    | (intro o w; cases o <;> simp only [created] <;>
       repeat' first | exact Nat.le_refl _ | exact Nat.zero_le _ | split)
    | split

variable {oracle : Oracle} {w : World} {d initial : Nat} {journal : Journal}
  {root : Frame}

/-- The dynamic premise used by the compositional cost analysis.
It refers to completed calls of this frame only. -/
def LimitsChildren (oracle : Oracle) (w : World) (d initial : Nat) (journal : Journal)
    (root : Frame) (b : CallBound) : Prop :=
  ∀ ⦃g j f sub o u j' left budget⦄, Visit @oracle w d initial journal root g j f budget →
    Call oracle w d g j f sub o u j' left →
    ∀ ⦃warm⦄, Accesses Fork.prague.spec w j f warm →
    ∀ ⦃xs⦄, Fork.Settlement oracle f warm
      (enter (grant w j g f) w d f warm (Fork.prague.spec.action f) sub) o u j' left xs →
    b.Holds xs o

theorem LimitsChildren.buffers {b : CallBound}
    (h : LimitsChildren oracle w d initial journal root b)
    (empty : root.returndata.size = 0) :
    Stack.ReplyLimit oracle w d initial journal root b.reply := by
  intro g j f budget reached
  change Gas.words f.returndata.size ≤ b.reply
  suffices f.returndata.size ≤ 32 * b.reply by unfold Gas.words; omega
  induction reached with
  | start => rw [empty]; exact Nat.zero_le _
  | @next _ _ before t _ _ here _ after _ ih =>
    have le := buffer before
    rw [after] at le
    have size : t.returndata.size ≤ before.returndata.size := le
    unfold observe
    split <;> exact Nat.le_trans size ih
  | @call _ _ before _ _ _ _ _ _ here hit _ =>
    have le := buffer before
    rw [hit.step] at le
    obtain ⟨_, warm, _, settled⟩ := hit.reply
    exact Nat.le_trans (le _ _) (h here hit warm settled).2

end Replay
end Omegyu.Evm.Gas
