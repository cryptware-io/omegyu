import Omegyu.Logic.Check
import Omegyu.Logic.Derive
import Omegyu.Std.Security.Deadline

/-!
# Laws of the deadline

`before` lets through exactly the calls made until the deadline.  A method
given a deadline runs as it did until then and fails with `Expired` after;
a method `protect` guards runs its check, then its body, until the
deadline.  `protect_all` and its consequences hold of every module.

Changes to `Omegyu/Std/Security/Deadline.lean` that these proofs reject, each made
and undone on 2026-12-13:

| Change | Rejected by |
|---|---|
| `before` requires `timestamp < deadline` | `before_run` |
| `guarded` drops the check | `call_guarded` |
| `protect` leaves the methods that may write as they are | `protect_all` |
-/

namespace Omegyu.Std.Deadline

variable {ι : Operand}

/-- What follows `before` runs until the deadline, and the call fails with
`Expired` after. -/
@[evm_simp] theorem before_run (deadline : U256) (ρ : Ty) (k : Unit → Stmt Ty.denote ι ρ)
    (c : Context) (s : State) :
    ((before (.var deadline) : Code Ty.denote ι Unit) ρ k).run c s
      = if c.timestamp ≤ deadline then (k ()).run c s
        else .error (.error Error.Expired.decl []) := by
  by_cases met : c.timestamp ≤ deadline <;> simp [before, met, evm_simp]

/-- `before` only checks. -/
theorem before_isCheck (deadline : Expr Ty.denote .u256) : (before (ι := ι) deadline).IsCheck :=
  Code.IsCheck.requireElse _ (Code.Fails.revertWith _ _)

/-- A method given a deadline, called with one, runs as it did until the
deadline and fails with `Expired` after. -/
theorem call_method (m : Method ι) (args : Values m.params) (deadline : U256) (c : Context)
    (s : State) :
    (method m).call (args.snoc deadline) c s
      = if c.timestamp ≤ deadline then m.call args c s
        else .error (.error Error.Expired.decl []) := by
  refine (Method.call_withParam m .u256 (fun _ deadline => before deadline) _ args deadline c
    s).trans ?_
  exact before_run _ _ (fun _ => (Fn.apply m.body args).indexed) c s

/-- A method `protect` guards, called with a deadline, runs its check of the
arguments and then its body until the deadline, and fails with `Expired`
after. -/
theorem call_guarded
    (check : (m : Method ι) → {V : Ty → Type} → Args V m.params → Code V ι Unit)
    (m : Method ι) (writes : m.mutability ≠ .view) (args : Values m.params) (deadline : U256)
    (c : Context) (s : State) :
    (guarded check m writes).call (args.snoc deadline) c s
      = if c.timestamp ≤ deadline then
          (check m (Values.vars args) m.result fun _ => Fn.apply m.body args).indexed.run c s
        else .error (.error Error.Expired.decl []) := by
  refine (Method.call_withParam (m.guard (check m) _) .u256 (fun _ deadline => before deadline) _
    args deadline c s).trans ?_
  refine (before_run deadline _ (fun _ =>
    (Fn.apply (m.guard (check m) (fun view => absurd view writes)).body args).indexed) c s).trans ?_
  exact congrArg (if c.timestamp ≤ deadline then · else _) (Method.call_guard m _ _ args c s)

/-- What holds of the views of a module and of each of its methods that may
write, checked and given a deadline, holds of every method of the module
protected. -/
theorem protect_all {P : Method ι → Prop}
    (check : (m : Method ι) → {V : Ty → Type} → Args V m.params → Code V ι Unit) {M : Module ι}
    (views : ∀ m ∈ M.methods, m.mutability = .view → P m)
    (writing : ∀ m ∈ M.methods, ∀ writes, P (guarded check m writes)) :
    (protect check M).All P :=
  Module.all_mapMethods.mpr fun m mem => by
    show P (Method.onWriting (guarded check) m)
    unfold Method.onWriting
    split
    · next view => exact views m mem view
    · next writes => exact writing m mem writes

/-- Every method of any module protected that may write is a method of the
module checked and given a deadline. -/
theorem protect_writing
    (check : (m : Method ι) → {V : Ty → Type} → Args V m.params → Code V ι Unit) (M : Module ι) :
    (protect check M).All fun m' => m'.mutability ≠ .view →
      ∃ m ∈ M.methods, ∃ writes, m' = guarded check m writes :=
  protect_all check (fun _ _ view writes => absurd view writes)
    fun m mem writes _ => ⟨m, mem, writes, rfl⟩

/-- Every view of any module protected is a view of the module, as it
was. -/
theorem protect_views
    (check : (m : Method ι) → {V : Ty → Type} → Args V m.params → Code V ι Unit) (M : Module ι) :
    (protect check M).All fun m' => m'.mutability = .view → m' ∈ M.methods :=
  protect_all check (fun _ mem _ _ => mem) fun _ _ writes view => absurd view writes

end Omegyu.Std.Deadline
