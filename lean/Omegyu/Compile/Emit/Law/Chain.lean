import Omegyu.Compile.Emit.Law.Sound
import Omegyu.Evm.Law.Assemble

/-!
# From intermediate code to bytes

`chain` joins the emitter's theorem (`emittedChecked_sound`) to the two
halves an optimiser of assembly owes (`Backward`, `NeverStuck`) and to the
assembler's (`assemble_sound`): the bytes run on the machine, under its
limits, as the intermediate code does, or exhaust.

The optimiser's halves are stated from a `Safe` original, one that never
gets stuck nor finds the stack short; the emitter's code is safe wherever
its theorem applies (`safe_of_sound`).
-/

namespace Omegyu.Compile.Emit

open Omegyu.Evm

/-- A run of assembly never gets stuck nor finds the stack short, for any
number of steps. -/
def Safe (code : Array Instr) (codeEnd : Nat) (block : Block) (msg : Message) (world : World)
    (limits : Limits) : Prop :=
  ∀ fuel, ∃ r, Asm.execute code codeEnd fuel block msg world limits = some r ∧
    r.outcome ≠ .failed .stackUnderflow

/-- The optimiser's backward half: a run of the improved code that does not
exhaust is a run of the original, from a safe original. -/
def Backward (code improved : Array Instr) : Prop :=
  ∀ (codeEnd fuel : Nat) (block : Block) (msg : Message) (world : World) (limits : Limits)
    (r : Result),
    Safe code codeEnd block msg world limits →
    Asm.execute improved codeEnd fuel block msg world limits = some r →
    r.outcome.exhausted = false →
    ∃ fuel', Asm.execute code codeEnd fuel' block msg world limits = some r

/-- The optimiser's other half: the improved code of a safe original never
gets stuck. -/
def NeverStuck (code improved : Array Instr) : Prop :=
  ∀ (codeEnd fuel : Nat) (block : Block) (msg : Message) (world : World) (limits : Limits),
    Safe code codeEnd block msg world limits →
    Asm.execute improved codeEnd fuel block msg world limits ≠ none

theorem ends_not_underflow {self : Address} {static : Bool} {start : World}
    {deployed : ByteArray} {o : Ir.Outcome} {r : Result}
    (ends : Ends self static start deployed o r) : r.outcome ≠ .failed .stackUnderflow := by
  intro under
  obtain ⟨outcome, w⟩ := r
  simp only at under
  subst under
  rcases ends with ex | agrees | ⟨_, static, _⟩
  · simp [Outcome.exhausted, Fault.exhausts] at ex
  · cases o <;> simp [Agrees] at agrees
  · rcases static with h | h <;> cases h

/-- The emitter's code is safe under any limits where the emitter's theorem
applies. -/
theorem safe_of_sound {program : Ir.Code} {code : Array Instr} {cert : Check.Certificate}
    (sound : SoundExecute program code cert) {codeEnd : Nat} {block : Block} {msg : Message}
    {world : World} {c : Ir.Context} {m : Ir.Machine} (nonempty : msg.code.size ≠ 0)
    (start : Start cert codeEnd block msg world c m)
    (calls : program.calls = true → CallsAgree c block msg 0)
    (avoids : Ir.Avoids ⟨cert.frame, cert.heapBase⟩ c program m) (limits : Limits) :
    Safe code codeEnd block msg world limits := by
  intro fuel
  obtain ⟨ru, runs, ends⟩ := sound codeEnd fuel block msg world c m nonempty start calls avoids
  cases h : Asm.execute code codeEnd fuel block msg world limits with
  | none =>
    rw [Asm.execute_stuck h] at runs
    cases runs
  | some r =>
    refine ⟨r, rfl, ?_⟩
    cases ex : r.outcome.exhausted with
    | true =>
      intro under
      rw [under] at ex
      simp [Outcome.exhausted, Fault.exhausts] at ex
    | false =>
      rw [Asm.execute_unbounded h ex] at runs
      cases runs
      exact ends_not_underflow ends

/-- From intermediate code to bytes: when `emittedChecked` returns code, the
optimiser's halves hold of its improvement, and the improved code assembles
to `bytes` that decode back, the machine's run of a message whose code
starts with `bytes`, for any number of steps and under the machine's limits,
exhausts or ends as the intermediate code does. -/
theorem chain {program : Ir.Code} {scratch runtimeSize : Nat} {code improved : Array Instr}
    {cert : Check.Certificate} {bytes rest : ByteArray}
    (emitted : emittedChecked program scratch runtimeSize = .ok (code, cert))
    (backward : Backward code improved) (neverStuck : NeverStuck code improved)
    (decodes : decodesBack improved bytes = true)
    {fuel : Nat} {block : Block} {msg : Message} {world : World} {c : Ir.Context}
    {m : Ir.Machine} (loaded : msg.code = bytes ++ rest) (nonempty : msg.code.size ≠ 0)
    (start : Start cert bytes.size block msg world c m)
    (calls : program.calls = true → CallsAgree c block msg 0)
    (avoids : Ir.Avoids ⟨cert.frame, cert.heapBase⟩ c program m) :
    Ends msg.self msg.static world (deployedBytes cert bytes.size msg) (program.run c {} m)
      (execute fuel block msg world) := by
  have sound := (emittedChecked_sound emitted).execute
  have safe := safe_of_sound sound nonempty start calls avoids .machine
  cases h : Asm.execute improved bytes.size fuel block msg world .machine with
  | none => exact absurd h (neverStuck bytes.size fuel block msg world .machine safe)
  | some r =>
    rw [assemble_sound decodes loaded h]
    cases ex : r.outcome.exhausted with
    | true => exact .inl ex
    | false =>
      obtain ⟨fuel', runs⟩ := backward bytes.size fuel block msg world .machine r safe h ex
      obtain ⟨ru, runsU, ends⟩ :=
        sound bytes.size fuel' block msg world c m nonempty start calls avoids
      rw [Asm.execute_unbounded runs ex] at runsU
      cases runsU
      exact ends

end Omegyu.Compile.Emit
