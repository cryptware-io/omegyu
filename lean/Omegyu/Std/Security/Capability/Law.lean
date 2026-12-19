import Omegyu.Std.Security.Capability
import Omegyu.Logic.Simp

/-! A successful authorization is evaluated in the original state.
The protected continuation starts in exactly that state.

With a passing control, discarding the extension broke `optional_some`,
granting everyone the owner permission broke `owner_allows` and skipping
the authorization check broke `authorize_ok`.
-/

namespace Omegyu

variable {ι : Operand}

theorem Module.optional_none {α : Type _} (install : α → Module ι) :
    (optional none install).methods = [] := rfl

theorem Module.optional_some {α : Type _} (install : α → Module ι) (value : α) :
    (optional (some value) install).methods = (install value).methods := rfl

namespace Std.Authority

def Allows (a : Authority) (c : Context) (s : State) : Prop :=
  (a.check (ι := ι)).toUnit.run c s = .ok ((), s)

theorem authorize_ok (a : Authority) {c : Context} {s : State} {τ : Ty}
    {k : Unit → Stmt Ty.denote ι τ} {r : τ.denote × State}
    (ok : (a.authorize τ k).run c s = .ok r) :
    a.Allows (ι := ι) c s ∧ (k ()).run c s = .ok r := by
  rw [authorize, Code.block_unit, Code.exec, Stmt.run] at ok
  obtain ⟨⟨_, after⟩, passed, result⟩ := (Except.bind_eq_ok _ _ _).mp ok
  have same := a.passive.of_ok (k := fun _ => Stmt.ret (τ := .unit) (.const ())) passed
  change Except.ok ((), s) = Except.ok ((), after) at same
  cases same
  exact ⟨passed, result⟩

theorem owner_allows (o : StoreOf Ownable.State) (c : Context) (s : State) :
    (owner o).Allows (ι := ι) c s ↔ ∃ path, (o (V := Ty.denote)).path.eval c = .ok path ∧
      Ownable.entitled c.caller (s.get ((o (V := Ty.denote)).toPlace path).fst) := by
  unfold Allows owner Code.toUnit
  rw [Ownable.onlyOwner_run]
  cases h : (o (V := Ty.denote)).path.eval c with
  | error e => simp [bind, Except.bind]
  | ok path =>
    by_cases eq : Ownable.entitled c.caller (s.get ((o (V := Ty.denote)).toPlace path).fst)
    · simp [bind, Except.bind, eq, Stmt.run, Expr.eval, pure, Except.pure]
    · simp [bind, Except.bind, eq]

end Std.Authority
end Omegyu
