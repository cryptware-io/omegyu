import Omegyu.Evm.Resource.Analysis
import Omegyu.Evm.Resource.Prague
import Omegyu.Evm.Law.Machine

/-!
# Erasing gas accounting in one frame

Keep the actual grant and access journal along each reachable prefix.
A child need only produce the same continuation in the reference
machine. In particular its unused gas and any rolled-back effects are
invisible to that machine. No premise mentions the parent's result.
-/

namespace Omegyu.Evm.Gas

namespace Replay

variable {oracle : Oracle} {w : World} {d g : Nat} {j : Journal} {f : Frame}

def grant (w : World) (j : Journal) (g : Nat) (f : Frame) : Nat :=
  Fork.prague.grant f (g - Fork.prague.spec.debit w j f)

def remaining (w : World) (j : Journal) (g : Nat) (f : Frame) : Nat :=
  g - Fork.localDebit .prague w j f

/-- A direct child of the current frame, including depth refusals and
failures. The caller has paid for the instruction and seen this reply. -/
structure Call (oracle : Oracle) (w : World) (d g : Nat) (j : Journal) (f : Frame)
    (sub : Subcall) (o : Outcome) (u : World) (j' : Journal) (left : Nat) : Prop where
  admitted : Fork.Admitted .prague w j f g
  step : Evm.step f limits = .call sub
  ordinary : Prague.Upper.consumes (opcode f)
  reply : ∃ warm, Accesses Fork.prague.spec w j f warm ∧
    ∃ xs, Fork.Settlement oracle f warm
      (enter (grant w j g f) w d f warm (Fork.prague.spec.action f) sub) o u j' left xs

/-- Only the budget can differ when the previous opcode was GAS. -/
def setBudget (budget : Option Nat) : Step → Step
  | .call sub => .call { sub with budget }
  | .next t => .next t
  | .halt o => .halt o

def referenceBudget (f : Frame) : Option Nat :=
  match step f .unbounded with
  | .call sub => sub.budget
  | _ => none

/-- Only the root and successors of admitted instructions in this
frame are relevant to the external assumption. The last index records
the reference budget before GAS replaces the first operand. -/
inductive Visit (oracle : Oracle) (w : World) (d : Nat) (initial : Nat)
    (journal : Journal) (root : Frame) : Nat → Journal → Frame → Option Nat → Prop where
  | start : Visit @oracle w d initial journal root initial journal root (referenceBudget root)
  | next {g j f t warm budget} (here : Visit @oracle w d initial journal root g j f budget)
      (ok : Fork.Admitted .prague w j f g) (step : Evm.step f limits = .next t)
      (access : Accesses Fork.prague.spec w j f warm) :
      Visit @oracle w d initial journal root (remaining w j g f) warm
        (observe (opcode f) (remaining w j g f) t) (referenceBudget t)
  | call {g j f sub o u j' left budget} (here : Visit @oracle w d initial journal root g j f budget)
      (hit : Call oracle w d g j f sub o u j' left) :
      Visit @oracle w d initial journal root (remaining w j g f - grant w j g f + left)
        j' (sub.resume o u) (referenceBudget (sub.resume o u))

/-- Agreement at a call boundary is about what the caller sees.
An exceptional child can match an empty revert. -/
def Agrees (budget : Option Nat) (b : Block) (d : Nat) (sub : Subcall) (o : Outcome) (u : World) : Prop :=
  ∃ n, ∀ fuel ≥ n, ∃ o' u',
    answer budget d sub.msg sub.world (fun _ =>
      Frame.run .unbounded fuel (d + 1) sub.world (.enter b sub.msg sub.world)) = .ok (o', u') ∧
    sub.resume o' u' = sub.resume o u

def Children (oracle : Oracle) (w : World) (d initial : Nat) (journal : Journal) (root : Frame) :
    Prop :=
  ∀ {g j f sub o u j' left budget}, Visit @oracle w d initial journal root g j f budget →
    Call oracle w d g j f sub o u j' left → Agrees budget f.block d sub o u

/-- The visible result is the complete post-world on success and the
starting world on failure. Undoing the initial transfer and charging
fees are transaction operations outside this frame. -/
def result (start : World) {n : Nat} (x : Exit n) : Result :=
  ⟨x.visible, x.world start⟩

theorem result_live (start : World) {n : Nat} (x : Exit n) :
    (result start x).outcome.exhausted = false := by cases x <;> rfl

/-- Two states need the same next operation, block and current world.
They may disagree on a GAS word consumed by the next CALL. -/
structure Same (f t : Frame) : Prop where
  step : Evm.step f .unbounded = setBudget (referenceBudget f) (Evm.step t .unbounded)
  block : f.block = t.block
  world : f.world = t.world

theorem Same.refl (f : Frame) : Same f f := by
  refine ⟨?_, rfl, rfl⟩
  unfold referenceBudget
  cases Evm.step f .unbounded <;> rfl

structure Local (f : Frame) : Prop where
  ordinary : ∀ a, Fork.prague.spec.action f ≠ .destroy a
  ignores : ∀ t, step f limits = .next t → ∀ g, Same t (observe (opcode f) g t)

theorem Local.unbounded (ok : Local f) (adm : Fork.Admitted .prague w j f g) :
    step f .unbounded = step f limits := by
  rcases step_cut f limits with same | cut | cut
  · exact same.symm
  all_goals
    have fault := adm.2.2
    change Fork.fault .prague f (step f limits) = false at fault
    simp only [cut, Fork.fault] at fault
    split at fault
    · exact False.elim (ok.ordinary _ (by assumption))
    · contradiction

private theorem same_exit {a b : Nat} {x : Exit a} {y : Exit b}
    (eq : (⟨a, x⟩ : (n : Nat) × Exit n) = ⟨b, y⟩) (start : World) :
    Fork.failed x = Fork.failed y ∧ result start x = result start y :=
  ⟨congrArg (fun p : (n : Nat) × Exit n => Fork.failed p.2) eq,
    congrArg (fun p : (n : Nat) × Exit n => result start p.2) eq⟩

variable {initial : Nat} {journal : Journal} {root : Frame}

/-- A successful metered run provides its own finite reference fuel. -/
def Restores (oracle : Oracle) (w : World) (d initial : Nat) (journal : Journal) (root : Frame)
    (j : Journal) (f : Frame) : Prop :=
  ∀ {g ref} (_same : Same ref f)
    (_here : Visit @oracle w d initial journal root g j f (referenceBudget ref))
    {h : Height f} {out : Answer g (active f)},
    run oracle w (g + 1) g (Nat.lt_succ_self _) d j f h = .ok out →
    Fork.failed out.result = false →
    ∃ fuel, Frame.run .unbounded fuel d root.world ref = result root.world out.result

private theorem restore_tail {t ref : Frame} {j' : Journal} {n budget : Nat}
    {out : Answer g n} {prior : History}
    (continuation : Restores oracle w d initial journal root j' t)
    (same : Same ref t) (here : Visit @oracle w d initial journal root budget j' t (referenceBudget ref))
    (suffix : Fork.Suffix oracle w d j' t budget out prior) (live : Fork.failed out.result = false) :
    ∃ fuel, Frame.run .unbounded fuel d root.world ref = result root.world out.result := by
  obtain ⟨_, _, ran, _, exit⟩ := suffix
  obtain ⟨noFault, final⟩ := same_exit exit root.world
  obtain ⟨n, done⟩ := continuation same here ran (noFault.trans live)
  exact ⟨n, done.trans final⟩

private theorem closed {n : Nat} {o : Outcome} {warm : Journal} {x : Exit n}
    (ok : Local f) (done : Fork.Closed .prague f o warm x) (start : World) :
    (match o with
    | .returned data => (⟨.returned data, f.world⟩ : Result)
    | outcome => ⟨outcome, start⟩) = result start x := by
  unfold Fork.Closed at done
  split at done
  · exact False.elim (ok.ordinary _ (by assumption))
  · cases o <;> cases done <;> rfl

theorem Local.restores (ok : Local f)
    (external : ∀ sub, step f limits = .call sub →
      Prague.Upper.consumes (opcode f) ∧ Children oracle w d initial journal root)
    (tail : ∀ {j' t}, Follows oracle w d j f j' t → Restores oracle w d initial journal root j' t) :
    Restores oracle w d initial journal root j f := by
  intro g ref same here h out done live
  have less := Nat.lt_succ_self g
  rcases Fork.execution less h done with ⟨adm, _⟩ | ⟨_, _, failed, _⟩
  case inr => exact False.elim (by rw [failed] at live; contradiction)
  have unlim := ok.unbounded adm
  cases after : step f limits with
  | halt o =>
    obtain ⟨_, _, _, _, exit⟩ := Fork.termination less h done adm after
    refine ⟨1, ?_⟩
    rw [Frame.run, same.step, unlim, after, setBudget, same.world]
    cases o <;> exact closed ok exit root.world
  | next t =>
    obtain ⟨_, _, warm, access, suffix⟩ := Fork.transition less h done adm after
    obtain ⟨n, eq⟩ := restore_tail (tail (.next after access _))
      (ok.ignores t after _) (here.next adm after access) suffix live
    refine ⟨n+1, ?_⟩
    rw [Frame.run, same.step, unlim, after, setBudget]
    exact eq
  | call sub =>
    obtain ⟨warm, access, o, u, j', left, bill, settlement, suffix⟩ :=
      Fork.invocation less h done adm after
    have hit : Call oracle w d g j f sub o u j' left :=
      ⟨adm, after, (external sub after).1, warm, access, bill.events, settlement⟩
    obtain ⟨n, agreed⟩ := (external sub after).2 here hit
    obtain ⟨m, eq⟩ := restore_tail (tail (.call after access _ settlement))
      (.refl _) (here.call hit) suffix live
    obtain ⟨o', u', reply, resumed⟩ := agreed (max n m) (Nat.le_max_left ..)
    refine ⟨max n m + 1, ?_⟩
    rw [Frame.run, same.step, unlim, after, setBudget, same.block]
    dsimp only
    rw [reply]
    dsimp only
    rw [resumed, Frame.run_mono (Nat.le_max_right n m) _, eq]
    intro exhausted
    have ended := result_live root.world out.result
    rw [← eq, exhausted] at ended
    contradiction

/-- Every successful analysis whose inspected states erase local gas
reads admits reference execution on all its funded paths. -/
theorem restores {σ : Type} (model : Analysis σ oracle)
    (ordinary : ∀ {s j f a next}, model.holds s w d j f →
      model.inspect s = some (a, next) → Local f ∧ (∀ sub, step f limits = .call sub → a.invokes ∧ Prague.Upper.consumes (opcode f)))
    {s : σ} {fuel : Nat} {a : Estimate}
    (rep : model.holds s w d j f) (solved : model.solve fuel s = some a)
    (external : a.invokes → Children oracle w d initial journal root) :
    Restores oracle w d initial journal root j f := by
  induction fuel generalizing s j f a with
  | zero => contradiction
  | succ n ih =>
    intro g ref same here h out run live
    obtain ⟨_, _, _, check, all, rfl⟩ := model.decompose solved
    obtain ⟨_, _, successors⟩ := model.sound rep h check
    obtain ⟨ok, invokes⟩ := ordinary rep check
    refine ok.restores (fun sub call =>
      ⟨(invokes sub call).2, external (by simp [Estimate.seq, (invokes sub call).1])⟩) ?_
      same here run live
    intro j' t follows
    obtain ⟨x, mem, holds⟩ := successors follows
    obtain ⟨_, result, calls⟩ := Analysis.solved all mem
    exact ih holds result fun hit => external (by simp [Estimate.seq, calls hit])

end Replay

end Omegyu.Evm.Gas
