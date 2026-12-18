import Omegyu.Compile.Assembly.Law.Sound
import Omegyu.Evm.Asm.Law
import Omegyu.Evm.Law.Assemble

/-!
# From the emitter to the machine

The emitter's guarantee, stated as a hypothesis on the assembly it emits:
for every fuel and without limits, the assembly is not stuck and ends
exhausted or agreeing with the source, and agreeing is never a failure for
a short stack.  Then the bytes of the checked optimised assembly end, on
the machine, exhausted or agreeing (`chain`): `optimiseChecked_sound`
carries the guarantee across the optimiser, and `assemble_sound` across
the assembler.

No mutation of the checker reaches `chain` past `optimiseChecked_sound`,
which rejects `optimiseChecked` keeping the optimised code unchecked.
-/

namespace Omegyu.Compile.Assembly

open Omegyu.Evm (Instr World Message Result Outcome Fault decodesBack)

/-- An exhausted outcome is no failure for a short stack. -/
theorem exhausted_ne {o : Outcome} (h : o.exhausted = true) : o ≠ .failed .stackUnderflow := by
  intro e
  subst e
  simp [Outcome.exhausted, Fault.exhausts] at h

/-- At the final code size, a non-timeout result is reachable on the
unbounded byte machine exactly when it is reachable before optimisation.
This includes the loaded suffix, such as constructor arguments, on both sides. -/
theorem assembled_iff {fork : Evm.Fork} {code : Array Instr} {bytes rest : ByteArray}
    (back : decodesBack (optimiseChecked code fork) bytes = true)
    {block : Evm.Block} {msg : Message} {world : World} {depth : Nat} (loaded : msg.code = bytes ++ rest)
    (unstuck : ∀ fuel, loadedRun code bytes.size fuel depth block msg world ≠ none)
    (deep : ∀ fuel r, loadedRun code bytes.size fuel depth block msg world = some r →
      r.outcome ≠ .failed .stackUnderflow)
    (r : Result) (ne : r.outcome ≠ .failed .outOfSteps) :
    (∃ n, Evm.Frame.run .unbounded n depth world (.enter block msg world) = r) ↔
      ∃ m, loadedRun code bytes.size m depth block msg world = some r := by
  obtain ⟨backward, never, forward⟩ :=
    optimiseChecked_sound fork code bytes.size block msg world depth unstuck deep
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨s, runs⟩ := Option.ne_none_iff_exists'.mp (never n)
    rw [Evm.Asm.run_agrees (Evm.Asm.laid_of_decodesBack back) (Evm.Asm.Agrees.start loaded) runs] at hn
    exact backward n r (hn ▸ runs) ne
  · rintro ⟨m, hm⟩
    obtain ⟨n, runs⟩ := forward m r hm ne
    exact ⟨n, Evm.Asm.run_agrees (Evm.Asm.laid_of_decodesBack back) (Evm.Asm.Agrees.start loaded) runs⟩

/-- Bytes that decode back to the checked optimised assembly end, on the
machine, exhausted or as the emitter's guarantee says. -/
theorem chain {fork : Evm.Fork} {code : Array Instr} {bytes rest : ByteArray}
    (back : decodesBack (optimiseChecked code fork) bytes = true)
    {block : Evm.Block} {msg : Message} {world : World} {depth : Nat} (loaded : msg.code = bytes ++ rest)
    (Agrees : Result → Prop)
    (agreeing : ∀ r, Agrees r → r.outcome ≠ .failed .stackUnderflow)
    (emitted : ∀ fuel, ∃ r,
      loadedRun code bytes.size fuel depth block msg world = some r ∧
        (r.outcome.exhausted = true ∨ Agrees r))
    (fuel : Nat) (limits : Evm.Limits := .machine) :
    (Evm.Frame.run limits fuel depth world (.enter block msg world)).outcome.exhausted = true ∨
      Agrees (Evm.Frame.run limits fuel depth world (.enter block msg world)) := by
  have unstuck : ∀ fuel,
      loadedRun code bytes.size fuel depth block msg world ≠ none := by
    intro fuel h
    obtain ⟨r, runs, _⟩ := emitted fuel
    rw [h] at runs
    cases runs
  have deep : ∀ fuel r,
      loadedRun code bytes.size fuel depth block msg world = some r →
        r.outcome ≠ .failed .stackUnderflow := by
    intro fuel r runs
    obtain ⟨r', runs', ends⟩ := emitted fuel
    rw [runs] at runs'
    cases runs'
    rcases ends with ex | ag
    · exact exhausted_ne ex
    · exact agreeing r ag
  cases ended : (Evm.Frame.run limits fuel depth world (.enter block msg world)).outcome.exhausted
  · right
    have ne : (Evm.Frame.run limits fuel depth world (.enter block msg world)).outcome ≠ .failed .outOfSteps := by
      intro e
      rw [e] at ended
      simp [Outcome.exhausted, Fault.exhausts] at ended
    obtain ⟨m, original⟩ := (assembled_iff back loaded unstuck deep _ ne).mp
      ⟨fuel, Evm.Frame.run_unbounded ended⟩
    obtain ⟨r, runs, ends⟩ := emitted m
    rw [original] at runs
    cases runs
    exact ends.resolve_left (by simp [ended])
  · exact .inl rfl

end Omegyu.Compile.Assembly
