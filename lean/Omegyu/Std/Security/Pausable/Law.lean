import Omegyu.Logic.Check
import Omegyu.Std.Security.Pausable

/-!
# Laws of the pause's guards

`whenNotPaused p` lets through exactly the calls made while the flag kept
at `p`, wherever that is, says the contract is not paused, and changes
nothing.

Mutations the proofs reject (2026-12-13):

* `whenNotPaused` requiring `stopped` instead of `!stopped`:
  `whenNotPaused_run` fails;
* `whenPaused` requiring `!stopped` instead of `stopped`: `whenPaused_run`
  fails;
* `whenNotPaused` writing the flag back before the requirement:
  `whenNotPaused_run` and `whenNotPaused_isCheck` fail.
-/

namespace Omegyu.Std.Pausable

variable {ι : Operand}

/-- What follows `whenNotPaused p` runs while the flag at `p` is clear, and
the call fails with `EnforcedPause` otherwise. -/
@[evm_simp] theorem whenNotPaused_run (p : Store Ty.denote Bool) (ρ : Ty)
    (k : Unit → Stmt Ty.denote ι ρ) (c : Context) (s : Omegyu.State) :
    ((whenNotPaused p) ρ k).run c s = p.path.eval c >>= fun path =>
      if s.get (p.toPlace path) then .error (.error Error.EnforcedPause.decl [])
      else (k ()).run c s := by
  cases h : p.path.eval c with
  | error failure => simp [whenNotPaused, evm_simp, h]
  | ok path =>
    simp only [whenNotPaused, evm_simp, h, Ref.toPlace]
    split <;> simp_all

/-- What follows `whenPaused p` runs while the flag at `p` is set, and the
call fails with `ExpectedPause` otherwise. -/
@[evm_simp] theorem whenPaused_run (p : Store Ty.denote Bool) (ρ : Ty)
    (k : Unit → Stmt Ty.denote ι ρ) (c : Context) (s : Omegyu.State) :
    ((whenPaused p) ρ k).run c s = p.path.eval c >>= fun path =>
      if s.get (p.toPlace path) then (k ()).run c s
      else .error (.error Error.ExpectedPause.decl []) := by
  cases h : p.path.eval c with
  | error failure => simp [whenPaused, evm_simp, h]
  | ok path =>
    simp only [whenPaused, evm_simp, h, Ref.toPlace]
    split <;> simp_all

/-- `whenNotPaused p` only checks. -/
theorem whenNotPaused_isCheck (p : Store Ty.denote Bool) :
    (whenNotPaused (ι := ι) p).IsCheck :=
  Code.IsCheck.load_requireElse _ _ fun _ => Code.Fails.revertWith _ _

end Omegyu.Std.Pausable
