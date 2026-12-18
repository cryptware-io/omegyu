import Omegyu.Evm.Asm.Semantics
import Omegyu.Evm.Law.Machine

/-!
# Laws of the meaning of assembly

A run of assembly that does not run out of steps ends the same with more
(`run_mono`); one that exhausts no stand-in for gas ends the same without
the limits (`run_unbounded`); and limits never make a run stuck
(`run_stuck`).  A step under limits is the step without, or stops at a
limit (`step_cut`), as the machine's is (`Evm.step_cut`).

Mutations of `Evm/Asm/Semantics.lean`, each made, seen to be rejected here
and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| a stack over the limit fails as an underflow (`Frame.advance`) | `Frame.advance_cut` |
| a stack over the limit gets stuck (`Frame.advance`) | `Frame.advance_cut` |
| a callee that exhausts a stand-in for gas is resumed (`run`) | `run_mono` |
-/

namespace Omegyu.Evm.Asm

/-! ## Limits -/

/-- A step under some limits is the step under none, or it stops at a limit. -/
def Step.Cut (limits : Limits) (s : Limits → Step) : Prop :=
  s limits = s .unbounded ∨ s limits = .halt (.failed .memoryLimit) ∨
    s limits = .halt (.failed .stackOverflow)

theorem Frame.advance_cut (limits : Limits) (f : Frame) (scene : Scene) (stack : List Val) :
    Step.Cut limits (f.advance · scene stack) := by
  simp only [Step.Cut, Frame.advance, Limits.overflows_unbounded, Bool.false_eq_true, ite_false]
  split
  · exact .inr (.inr rfl)
  · exact .inl rfl

theorem Frame.operate_cut (limits : Limits) (f : Frame) (op : Op) :
    Step.Cut limits (f.operate · op) := by
  simp only [Step.Cut, Frame.operate]
  cases operands? op.takes f.stack with
  | none => exact .inl rfl
  | some p =>
    obtain ⟨args, rest⟩ := p
    dsimp only
    cases Val.words args with
    | none => exact .inl rfl
    | some words =>
      dsimp only
      rcases Limits.perform_cut limits (op.plan f.msg f.block f.toScene words) with same | cut
      · rw [same]
        split
        · exact Frame.advance_cut limits f _ _
        · exact .inl rfl
        · exact .inl rfl
      · rw [cut]
        exact .inr (.inl rfl)

theorem step_cut (limits : Limits) (p : Program) (f : Frame) :
    Step.Cut limits (step · p f) := by
  simp only [Step.Cut, step]
  split
  · exact .inl rfl
  · exact Frame.operate_cut limits f _
  · exact Frame.advance_cut limits f _ _
  · exact Frame.advance_cut limits f _ _
  · next op _ =>
    cases op.kind <;> dsimp only
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · split
      · exact Frame.advance_cut limits f _ _
      · exact .inl rfl
    · exact Frame.operate_cut limits f op

/-! ## Runs -/

/-- A run that does not run out of steps ends the same with more, stuck or
not. -/
theorem run_mono {limits : Limits} {p : Program} {fuel fuel' : Nat} (more : fuel ≤ fuel')
    {depth : Nat} {start : World} {f : Frame}
    (ended : ∀ r, run limits p fuel depth start f = some r → r.outcome ≠ .failed .outOfSteps) :
    run limits p fuel' depth start f = run limits p fuel depth start f := by
  induction fuel generalizing fuel' depth start f with
  | zero => exact absurd rfl (ended _ rfl)
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, fuel' = m + 1 := ⟨fuel' - 1, by omega⟩
    have le : n ≤ m := by omega
    rw [run] at ended
    rw [run, run]
    generalize step limits p f = s at ended ⊢
    cases s with
    | stuck => rfl
    | next f' => exact ih le ended
    | halt o => cases o <;> rfl
    | call budget msg world resume =>
      simp only at ended ⊢
      by_cases shallow : callDepth ≤ depth
      · simp only [answer, shallow, ite_true] at ended ⊢
        exact ih le ended
      by_cases code : msg.code.size = 0
      · simp only [answer, shallow, code, ite_true, ite_false] at ended ⊢
        exact ih le ended
      rw [answer_runs shallow code] at ended ⊢
      rw [answer_runs shallow code]
      have callee : Evm.Frame.run limits m (depth + 1) world (.enter f.block msg world) =
          Evm.Frame.run limits n (depth + 1) world (.enter f.block msg world) := by
        apply Evm.Frame.run_mono le
        intro out
        refine ended ⟨.failed .outOfSteps, start⟩ ?_ rfl
        simp [Result.settle, out, Outcome.exhausted, Fault.exhausts]
      rw [callee]
      generalize (Evm.Frame.run limits n (depth + 1) world (.enter f.block msg world)).settle
        = e at ended ⊢
      cases e with
      | error r => rfl
      | ok q => exact ih le ended

/-- A run under some limits that exhausts no stand-in for gas runs the same
with no limits. -/
theorem run_unbounded {limits : Limits} {p : Program} {fuel depth : Nat} {start : World}
    {f : Frame} {r : Result} (runs : run limits p fuel depth start f = some r)
    (ended : r.outcome.exhausted = false) : run .unbounded p fuel depth start f = some r := by
  induction fuel generalizing depth start f with
  | zero =>
    cases runs
    simp [Outcome.exhausted, Fault.exhausts] at ended
  | succ n ih =>
    rw [run] at runs
    rw [run]
    rcases step_cut limits p f with same | cut | cut
    · rw [show step .unbounded p f = step limits p f from same.symm]
      generalize step limits p f = s at runs ⊢
      cases s with
      | stuck => exact runs
      | next f' => exact ih runs
      | halt o => cases o <;> exact runs
      | call budget msg world resume =>
        simp only at runs ⊢
        by_cases shallow : callDepth ≤ depth
        · simp only [answer, shallow, ite_true] at runs ⊢
          exact ih runs
        by_cases code : msg.code.size = 0
        · simp only [answer, shallow, code, ite_true, ite_false] at runs ⊢
          exact ih runs
        rw [answer_runs shallow code] at runs ⊢
        have callee :
            Evm.Frame.run .unbounded n (depth + 1) world (.enter f.block msg world) =
              Evm.Frame.run limits n (depth + 1) world (.enter f.block msg world) := by
          apply Evm.Frame.run_unbounded
          cases out : (Evm.Frame.run limits n (depth + 1) world
              (.enter f.block msg world)).outcome.exhausted
          · rfl
          · simp only [Result.settle, out, ite_true, Option.some.injEq] at runs
            subst runs
            simp [out] at ended
        rw [callee]
        generalize (Evm.Frame.run limits n (depth + 1) world (.enter f.block msg world)).settle
          = e at runs ⊢
        cases e with
        | error q => exact runs
        | ok q => exact ih runs
    · rw [show step limits p f = _ from cut] at runs
      cases runs
      simp [Outcome.exhausted, Fault.exhausts] at ended
    · rw [show step limits p f = _ from cut] at runs
      cases runs
      simp [Outcome.exhausted, Fault.exhausts] at ended

/-- A run that gets stuck under some limits gets stuck under none: limits
only cut a run short. -/
theorem run_stuck {limits : Limits} {p : Program} {fuel depth : Nat} {start : World} {f : Frame}
    (stuck : run limits p fuel depth start f = none) :
    run .unbounded p fuel depth start f = none := by
  induction fuel generalizing depth start f with
  | zero => cases stuck
  | succ n ih =>
    rw [run] at stuck
    rw [run]
    rcases step_cut limits p f with same | cut | cut
    · rw [show step .unbounded p f = step limits p f from same.symm]
      generalize step limits p f = s at stuck ⊢
      cases s with
      | stuck => rfl
      | next f' => exact ih stuck
      | halt o => cases o <;> cases stuck
      | call budget msg world resume =>
        simp only at stuck ⊢
        by_cases shallow : callDepth ≤ depth
        · simp only [answer, shallow, ite_true] at stuck ⊢
          exact ih stuck
        by_cases code : msg.code.size = 0
        · simp only [answer, shallow, code, ite_true, ite_false] at stuck ⊢
          exact ih stuck
        rw [answer_runs shallow code] at stuck ⊢
        have callee :
            Evm.Frame.run .unbounded n (depth + 1) world (.enter f.block msg world) =
              Evm.Frame.run limits n (depth + 1) world (.enter f.block msg world) := by
          apply Evm.Frame.run_unbounded
          cases out : (Evm.Frame.run limits n (depth + 1) world
              (.enter f.block msg world)).outcome.exhausted
          · rfl
          · simp [Result.settle, out] at stuck
        rw [callee]
        generalize (Evm.Frame.run limits n (depth + 1) world (.enter f.block msg world)).settle
          = e at stuck ⊢
        cases e with
        | error q => cases stuck
        | ok q => exact ih stuck
    · rw [show step limits p f = _ from cut] at stuck
      cases stuck
    · rw [show step limits p f = _ from cut] at stuck
      cases stuck

/-! ## Messages -/

/-- A message whose run does not run out of steps ends the same with more. -/
theorem execute_mono {code : Array Instr} {codeEnd fuel fuel' : Nat} (more : fuel ≤ fuel')
    {block : Block} {msg : Message} {world : World} {limits : Limits}
    (ended : ∀ r, execute code codeEnd fuel block msg world limits = some r →
      r.outcome ≠ .failed .outOfSteps) :
    execute code codeEnd fuel' block msg world limits =
      execute code codeEnd fuel block msg world limits := by
  unfold execute at ended ⊢
  split
  · rfl
  · next full =>
    rw [ite_eq_right full] at ended
    exact run_mono more ended

/-- A message under some limits that exhausts no stand-in for gas runs the
same with no limits. -/
theorem execute_unbounded {code : Array Instr} {codeEnd fuel : Nat} {block : Block}
    {msg : Message} {world : World} {limits : Limits} {r : Result}
    (runs : execute code codeEnd fuel block msg world limits = some r)
    (ended : r.outcome.exhausted = false) :
    execute code codeEnd fuel block msg world .unbounded = some r := by
  unfold execute at runs ⊢
  split
  · next empty => rwa [ite_eq_left empty] at runs
  · next full =>
    rw [ite_eq_right full] at runs
    exact run_unbounded runs ended

/-- A message that gets stuck under some limits gets stuck under none. -/
theorem execute_stuck {code : Array Instr} {codeEnd fuel : Nat} {block : Block}
    {msg : Message} {world : World} {limits : Limits}
    (stuck : execute code codeEnd fuel block msg world limits = none) :
    execute code codeEnd fuel block msg world .unbounded = none := by
  unfold execute at stuck ⊢
  split
  · next empty => rwa [ite_eq_left empty] at stuck
  · next full =>
    rw [ite_eq_right full] at stuck
    exact run_stuck stuck

end Omegyu.Evm.Asm
