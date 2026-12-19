import Omegyu.Logic.Simp

/-!
# Code that only checks

A guard such as "the caller is the owner" changes nothing: it fails, or what
follows it runs from the state the guard started in.  A law about code that
takes a guard as a parameter needs to know no more of it than this.

Mutations the proofs reject, each tried on `Omegyu/Dsl/Code.lean`
(2026-12-13):

* `revertWith` returning the zero of the result under a constant true
  condition: `Fails.revertWith` fails;
* `panicWith` returning the zero for the code `0`: `Fails.panicWith` fails;
* `requireElse` emitting an event before the condition: `requireElse`
  fails;
* `Ref.load` emitting an event before it reads: `load_requireElse` fails.
-/

namespace Omegyu.Code

variable {ι : Operand}

/-- Code that only checks: from any state it fails, or goes on from that
state. -/
def IsCheck (g : Code Ty.denote ι Unit) : Prop :=
  ∀ (ρ : Ty) (k : Unit → Stmt Ty.denote ι ρ) (c : Context) (s : State),
    (∃ failure, (g ρ k).run c s = .error failure) ∨ (g ρ k).run c s = (k ()).run c s

/-- Code that fails from any state, whatever would follow it. -/
def Fails (g : Code Ty.denote ι α) : Prop :=
  ∀ (ρ : Ty) (k : α → Stmt Ty.denote ι ρ) (c : Context) (s : State),
    ∃ failure, (g ρ k).run c s = .error failure

/-- A revert fails. -/
theorem Fails.revertWith (e : ErrorDecl) (args : Args Ty.denote e.params) :
    (Omegyu.revertWith (ι := ι) (α := α) e args).Fails := by
  intro ρ k c s
  simp only [Omegyu.revertWith, Stmt.run]
  cases args.encoded c with
  | error failure => exact ⟨failure, rfl⟩
  | ok ws => exact ⟨.error e ws, rfl⟩

/-- A panic fails. -/
theorem Fails.panicWith (code : Nat) :
    (Omegyu.panicWith (V := Ty.denote) (ι := ι) (α := α) code).Fails :=
  fun _ _ _ _ => ⟨_, rfl⟩

namespace IsCheck

variable {g h : Code Ty.denote ι Unit}

/-- When a check and what follows it succeed, what follows it succeeded
from the state the check started in. -/
theorem of_ok (check : g.IsCheck) {ρ : Ty} {k : Unit → Stmt Ty.denote ι ρ} {c : Context}
    {s : State} {r : ρ.denote × State} (ok : (g ρ k).run c s = .ok r) :
    (k ()).run c s = .ok r := by
  rcases check ρ k c s with ⟨failure, failed⟩ | same
  · rw [failed] at ok
    cases ok
  · rw [← same]
    exact ok

/-- Doing nothing is a check. -/
theorem pure : (Pure.pure () : Code Ty.denote ι Unit).IsCheck :=
  fun _ _ _ _ => .inr rfl

/-- Two checks in a row are a check. -/
theorem seq (first : g.IsCheck) (second : h.IsCheck) : (g >>= fun _ => h).IsCheck := by
  intro ρ k c s
  rcases first ρ (fun _ => h ρ k) c s with failed | same
  · exact .inl failed
  · rcases second ρ k c s with ⟨failure, failed⟩ | same'
    · exact .inl ⟨failure, same.trans failed⟩
    · exact .inr (same.trans same')

/-- A requirement is a check when what runs if it does not hold fails. -/
theorem requireElse (condition : Expr Ty.denote .bool) {otherwise : Code Ty.denote ι Empty}
    (fails : otherwise.Fails) : (Omegyu.requireElse condition otherwise).IsCheck := by
  intro ρ k c s
  simp only [Omegyu.requireElse, Stmt.run]
  cases condition.eval c with
  | error failure => exact .inl ⟨failure, rfl⟩
  | ok holds =>
    cases holds with
    | true => exact .inr rfl
    | false => exact .inl (fails ρ nofun c s)

/-- A requirement on a value read from storage is a check when what runs if
it does not hold fails. -/
theorem load_requireElse (r : Ref Ty.denote (.value τ))
    (condition : Expr Ty.denote τ → Expr Ty.denote .bool)
    {otherwise : Expr Ty.denote τ → Code Ty.denote ι Empty} (fails : ∀ x, (otherwise x).Fails) :
    (r.load >>= fun x => Omegyu.requireElse (condition x) (otherwise x)).IsCheck := by
  intro ρ k c s
  simp only [bind_apply, Ref.load, Code.stmt, Stmt.run]
  cases r.path.eval c with
  | error failure => exact .inl ⟨failure, rfl⟩
  | ok keys => exact requireElse _ (fails _) ρ k c s

end IsCheck
end Omegyu.Code
