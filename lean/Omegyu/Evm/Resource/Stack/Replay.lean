import Omegyu.Evm.Resource.Stack
import Omegyu.Evm.Resource.Replay

/-!
# Reading GAS at a compiler-generated call

The debit and the grant always use the metered value. The shared
instruction semantics uses the request only for the child's budget.
Check this condition only in the compiler's inspector. Hand-written
bytecode can still use GAS in arithmetic and get a resource estimate.
-/

namespace Omegyu.Evm.Gas.Stack

open Replay

open Prague.Upper (consumes)

private theorem same_plan {op : Op} (ok : consumes op) (msg : Message) (b : Block)
    (s : Scene) (a gas : U256) (xs : List U256) :
    op.plan msg b s (a :: xs) = op.plan msg b s (gas :: xs) := by
  cases op <;> cases ok <;> cases xs
  all_goals repeat' first | rfl | rename_i xs; cases xs

private theorem consumed {f : Frame} (op : Op) (decoded : opcode f = op)
    (ok : consumes op) (gas : U256) :
    step f .unbounded = setBudget (referenceBudget f)
      (step { f with stack := f.stack.set 0 gas } .unbounded) := by
  unfold referenceBudget
  change Op.decode f.msg.code f.pc = op at decoded
  have kind : op.kind = .operation := by cases op <;> cases ok <;> rfl
  obtain ⟨n, takes⟩ : ∃ n, op.takes = n+1 := by
    cases op <;> cases ok <;> simp [Op.takes]
  simp only [step, decoded, kind, Frame.operate, Frame.advance, operands?, takes]
  cases f.stack with
  | nil => rfl
  | cons a xs =>
    simp only [List.set, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
    by_cases len : n+1 ≤ xs.length + 1
    · simp only [len, ↓reduceIte, same_plan ok _ _ _ a gas]
      split
      · split <;> rfl
      · rfl
      · rfl
    · simp only [len, ↓reduceIte]
      rfl

/-- Check only reachable instructions in the executable prefix.
An immediate or an immutable byte equal to 0x5a is harmless. -/
def replayable (image : Image) (pc : Nat) : Bool :=
  let op := image.read pc
  decide (pc + op.size ≤ image.size) &&
    decide (Prague.category op.opcode.toNat ≠ 0xff) &&
    (if op = .gas then
      let next := image.read (pc + 1)
      decide (pc + 1 + next.size ≤ image.size) && consumes next
    else true)

private theorem gas_pc {f t : Frame} (op : opcode f = .gas) (after : step f limits = .next t) :
    t.pc = f.pc + 1 ∧ t.msg = f.msg := by
  change Op.decode f.msg.code f.pc = .gas at op
  simp only [step, op, Op.kind] at after
  change f.advance limits (f.pc + 1) f.toScene (_ :: f.stack) = .next t at after
  unfold Frame.advance at after
  split at after <;> cases after
  exact ⟨rfl, rfl⟩

theorem replayable_local {image : Image} {x : State} {f : Frame} (h : Holds image x f)
    (valid : replayable image x.pc = true) : Local f := by
  simp only [replayable, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨inside, noDestroy⟩, gas⟩ := valid
  have same : opcode f = image.read x.pc := by
    change Op.decode f.msg.code f.pc = _
    rw [h.pc]
    exact h.code.decode _ inside
  constructor
  · intro a
    change Prague.request f ≠ _
    unfold Prague.request Prague.classOf
    rw [← (Prague.decoded f).1, same]
    unfold Prague.action
    split <;> first | contradiction | simp_all
  · intro t after g
    unfold observe
    split
    · rename_i read
      obtain ⟨pc, msg⟩ := gas_pc read after
      rw [← same, ite_eq_left read] at gas
      simp only [Bool.and_eq_true, decide_eq_true_eq] at gas
      obtain ⟨inside', accepts⟩ := gas
      have eq : opcode t = image.read (x.pc + 1) := by
        change Op.decode t.msg.code t.pc = _
        rw [pc, h.pc, msg]
        exact h.code.decode _ inside'
      exact ⟨consumed _ eq accepts _, rfl, rfl⟩
    · exact .refl _

variable {oracle : Oracle}

/-- The compiler requires both a cost certificate and replay of its
gas operands. Both checks refer to exactly the same reachable PCs. -/
def checked (image : Image) (replies : Replies oracle) : Analysis Tracked oracle where
  index := some (Tracked.joins image)
  holds := (analysis image replies).holds
  inspect x := if replayable image x.pc then Tracked.inspect image replies.bound x else none
  terminal := (analysis image replies).terminal
  sound h _ found := by
    split at found
    · exact (Tracked.sound replies h found).2
    · contradiction

/-- Changing the provider preserves the whole analysis when its
certified tariff is unchanged. No query is made to either oracle. -/
theorem checked_eq {other : Oracle} {left : Replies oracle} {right : Replies other}
    (same : left.bound = right.bound) (image : Image) (fuel : Nat) :
    (checked image left).solve fuel = (checked image right).solve fuel := by
  apply Analysis.fold_eq
  · simp only [checked, same]
  · rfl

theorem checked_local {image : Image} {replies : Replies oracle}
    {w : World} {d : Nat} {f : Frame} {j : Journal} {x : Tracked}
    {a : Estimate} {next : List Tracked}
    (rep : (checked image replies).holds x w d j f)
    (ok : (checked image replies).inspect x = some (a, next)) :
    Local f ∧ (∀ sub, step f limits = .call sub → a.invokes ∧ consumes (opcode f)) := by
  simp only [checked] at ok
  split at ok <;> try contradiction
  exact ⟨replayable_local (image := image) (x := x.toState) rep.1 (by assumption),
    (Tracked.sound (d := d) (j := j) (w := w) replies (image := image) (x := x) rep ok).1⟩

end Omegyu.Evm.Gas.Stack
