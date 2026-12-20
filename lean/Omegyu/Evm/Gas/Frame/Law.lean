import Omegyu.Evm.Gas.Frame
import Omegyu.Evm.Gas.Call.Law

/-!
# Bounds for arbitrary metered frames
-/

namespace Omegyu.Evm.Gas

variable {fork : Fork} {g : Nat} {j : Journal} {f : Frame} {w : World}

/-- Evaluation is independent of the structural recursion index, even
when a child reverts or needs an external response. -/
theorem run_unique (oracle : Oracle fork) (w : World) (n m : Nat)
    (hn : g < n) (hm : g < m) : run oracle w n g hn = run oracle w m g hm := by
  induction n generalizing g m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [run, run]
      congr 1
      funext budget lower
      exact ih _ _ _

/-- The remaining gas after GAS itself is the word a successor reads. -/
theorem gas_word (h : opcode f = .gas) (height : f.stack.length < 1024)
    {next : Frame} (after : step f limits = .next next) {remaining : Nat}
    (fits : remaining < 2 ^ 256) :
    (observe (opcode f) remaining next).stack =
      (⟨⟨remaining, fits⟩⟩ : U256) :: f.stack := by
  simp only [opcode, Instructions.prague] at h ⊢
  simp [step, h, Op.kind, Frame.operate, Op.takes, operands?, Limits.perform, Op.plan,
    Frame.advance, Limits.overflows, limits, Nat.not_lt.mpr height] at after
  subst next
  simp [observe, h, BitVec.ofNat, Fin.ofNat, Nat.mod_eq_of_lt fits]

theorem stack_refusal (h : Height f) (failure : step f limits = .halt (.failed .stackOverflow)) :
    f.stack.length = 1024 ∧ ∃ t, step f .unbounded = .next t ∧ t.stack.length = 1025 := by
  have bound := step_checked (Height.inside h)
  rw [failure] at bound
  generalize step f .unbounded = u at bound ⊢
  cases bound with
  | stack full growth _ =>
    have eq : 1024 = f.stack.length := Option.some.inj full
    exact ⟨eq.symm, _, rfl, by omega⟩
  | ok _ safe =>
    cases safe with
    | halt regular => contradiction

theorem no_code (run : Smaller g) {gas : Nat} (less : gas < g) (r : Request gas fork)
    (empty : r.msg.code.size = 0) :
    start run less r = .ok ⟨gas, .returned .empty r.world r.journal, .empty gas 0⟩ := by
  simp [start, empty]

theorem short_budget (oracle : Oracle fork) (run : Smaller g) (d : Nat)
    (h : Height f) (ready : Ready f fork.isa) (short : g < (quote w j f ready).required) :
    tick oracle w g run d j f h = .ok (abort g d h .outOfGas) := by
  simp [tick, advance, ready, Nat.not_le.mpr short]
  rfl

theorem underflow (oracle : Oracle fork) (run : Smaller g) (d : Nat)
    (h : Height f) (short : f.stack.length < (opcode f fork.isa).takes) :
    tick oracle w g run d j f h = .ok (abort g d h (.instruction .stackUnderflow)) := by
  have no : ¬Ready f fork.isa := Nat.not_le.mpr short
  simp [tick, advance, no]
  rfl

/-- Use either the full peak or a depth-specific one. External
responses contribute gas and no sampled instructions. -/
theorem Answer.resources (out : Answer g 0) :
    let events := out.ledger.events
    g - out.left = events.known + (events.external.map External.used).sum ∧
    events.peak Event.height ≤ 1024 ∧
    Memory.price (events.peak Event.size) ≤ events.known ∧
    Memory.price (events.peak Event.size) + out.left ≤ g := by
  have bound := out.ledger.bounds
  rw [show Memory.price 0 = 0 from rfl, Nat.zero_add] at bound
  exact ⟨out.ledger.equation, bound.1, bound.2, out.ledger.budget⟩

/-- Every reached child records the grant specified by the 63/64 rule
and the value stipend. The recorded message is the one the machine issued.
Increasing the expected grant by one broke the proof. -/
theorem invoke_grant {fork : Fork} {g d : Nat} {w : World} {j : Journal} {f : Frame}
    {oracle : Oracle fork} {k : Smaller g} {out : Answer g (active f)}
    (p : Paid g w j f fork) (sub : Subcall)
    (stepEq : step f limits fork.isa.decode fork.isa.plan = .call sub)
    (done : Move.finish k d (invoke oracle k d p sub stepEq) = .ok out) :
    ∃ grant record nested rest,
      out.ledger.children = .child grant record nested :: rest ∧ record.msg = sub.msg ∧
      grant = p.terms.action.forward (g - (p.own + p.terms.action.stipend)) +
        p.terms.action.stipend := by
  unfold invoke at done
  dsimp only at done
  split at done
  all_goals simp only [bind, Except.bind, pure, Except.pure] at done
  all_goals try split at done
  all_goals simp only [Move.finish, Except.map] at done
  all_goals try contradiction
  all_goals split at done <;> first | contradiction | cases done
  all_goals exact ⟨_, _, _, _, rfl, rfl, (splitGas _ _ _ _).assigned⟩

end Omegyu.Evm.Gas
