import Omegyu.Data.Word.Law
import Omegyu.Ir.Law.Free
import Omegyu.Ir.Pass.Checks

/-!
# Fusing checks keeps what code does

Fused code ends every call as the code did, from every machine and in
every scope: `Code.run_fuse`.

Mutations of `Pass/Checks.lean`, each made, seen to be rejected here and
undone after checking the proof failures.

| Mutation | Rejected at |
|---|---|
| a revert of any size counts as reverting with no data | `run_quiet` |
| checks fuse across a binding of a variable the first one reads | `run_joined` |
| fused checks revert when both fail, an `AND` for the `OR` | `run_joined` |
| invert equality with OR | `Expr.inverted_eval` |
| use AND under a shared right shift | `Expr.factor?_eval` |
| discard the third guard when grouping the first two | `Expr.either_eval` |
| replace positive by zero | `Expr.test_zero` |
| compare with zero using bitwise NOT | `Expr.equality_eval` |
-/

namespace Omegyu.Ir

/-- No bytes of memory. -/
theorem Memory.read_zero (m : Memory) (offset : Nat) :
    m.read offset (0 : U256).toNat = ⟨#[]⟩ := by
  simp [Memory.read]

/-- An access of no byte touches no cell. -/
theorem hit_nothing (cells : Option Cells) (offset : Nat) :
    Cells.hit cells offset (0 : U256).toNat = false :=
  Cells.hit_zero cells offset

/-- The negation of a word is not zero exactly when the word is zero. -/
theorem Expr.negation_eval (c : Context) (ρ : Vars) (e : Expr) :
    e.negation.eval c ρ ≠ 0 ↔ e.eval c ρ = 0 := by
  unfold Expr.negation
  split
  next w =>
    simp only [Expr.eval, Op1.eval, ofBool]
    by_cases h : w.eval c ρ = 0 <;> simp [h]
  next =>
    simp only [Expr.eval, Op1.eval, ofBool]
    by_cases h : e.eval c ρ = 0 <;> simp [h]

theorem Expr.inverted_eval (c : Context) (ρ : Vars) (e : Expr) :
    e.inverted.eval c ρ ≠ 0 ↔ e.eval c ρ = 0 := by
  unfold inverted
  split
  · rename_i a b
    by_cases eq : a.eval c ρ = b.eval c ρ <;>
      simp [eval, Op2.eval, ofBool, BitVec.xor_eq_zero_iff, eq]
  · exact negation_eval c ρ _

theorem Expr.factor?_eval (c : Context) (ρ : Vars) {a b e : Expr}
    (found : factor? a b = some e) :
    e.eval c ρ = (a.eval c ρ ||| b.eval c ρ) := by
  unfold factor? at found
  split at found <;> repeat' split at found
  all_goals simp only [beq_iff_eq, Option.some.injEq, reduceCtorEq] at * <;> subst_vars
  · apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [eval, Op2.eval, BitVec.getLsbD_ushiftRight]
  · simp only [eval, Op2.eval]
    split
    · apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp [BitVec.getLsbD_shiftLeft, Bool.and_or_distrib_left]
    · simp
  · exact BitVec.and_or_distrib_right
  · exact BitVec.and_or_distrib_left

theorem Expr.either_eval (c : Context) (ρ : Vars) (a b : Expr) :
    (either a b).eval c ρ = (a.eval c ρ ||| b.eval c ρ) := by
  unfold either
  split
  · exact factor?_eval c ρ ‹_›
  · split
    · split
      · simp only [eval, Op2.eval, factor?_eval c ρ ‹_›, BitVec.or_assoc]
      · rfl
    · rfl

theorem Expr.equality_eval (c : Context) (ρ : Vars) (a b : Expr) :
    (equality a b).eval c ρ = Op2.eq.eval (a.eval c ρ) (b.eval c ρ) := by
  unfold equality
  split
  · subst a
    simp [eval, Op1.eval, Op2.eval, ofBool, eq_comm (a := (0#256))]
  · split
    · subst b
      rfl
    · rfl

theorem Expr.test_zero (c : Context) (ρ : Vars) (e : Expr) :
    e.test.eval c ρ = 0#256 ↔ e.eval c ρ = 0#256 := by
  induction e using test.induct with
  | case1 e ih =>
    rw [test]
    apply Decidable.not_iff_not.mp
    rw [show (¬e.test.inverted.eval c ρ = 0#256) ↔ e.test.eval c ρ = 0#256 from
      inverted_eval c ρ _, ih]
    by_cases h : e.eval c ρ = 0#256 <;> simp [eval, Op1.eval, ofBool, h]
  | case2 a b ha hb =>
    rw [test, either_eval]
    simp only [eval, Op2.eval, BitVec.or_eq_zero_iff, ha, hb]
  | case3 a b => rw [test, equality_eval, eval]
  | case4 x | case6 x =>
    simp [test, eval, Op2.eval, ofBool]
    exact (decide_eq_false_iff_not.trans (BitVec.not_lt.trans BitVec.le_zero_iff)).symm
  | case5 _ _ h | case7 _ _ h => simp only [test, h, ↓reduceIte]
  | case8 => rw [test] <;> assumption

namespace Code

/-- Code that reverts with no data does so from every machine. -/
theorem run_quiet (c : Context) {code : Code} (quiet : code.quiet = true) (s : Scope)
    (m : Machine) : code.run c s m = .reverted ⟨#[]⟩ := by
  match code, quiet with
  | revert offset (.lit w), quiet =>
    have zero : w = 0 := by simpa [Code.quiet] using quiet
    subst zero
    simp only [run, Expr.eval, hit_nothing, Bool.false_eq_true, ite_false]
    rw [Memory.read_zero]

/-- A check reverts with no data when its failure word is not zero, and
runs the code after it otherwise. -/
theorem run_check (c : Context) {condition : Expr} {nonzero zero after : Code} {failure : Expr}
    (found : check condition nonzero zero = some (failure, after)) (s : Scope) (m : Machine) :
    (branch condition nonzero zero).run c s m =
      if failure.eval c s.vars ≠ 0 then .reverted ⟨#[]⟩ else after.run c s m := by
  unfold check at found
  split at found
  next quiet =>
    cases found
    simp only [run, run_quiet c quiet]
  next =>
    split at found
    next quiet =>
      cases found
      simp only [run, run_quiet c quiet, Expr.inverted_eval]
      by_cases h : condition.eval c s.vars = 0 <;> simp [h]
    next => cases found

/-- Bindings run their expressions in order. -/
theorem run_lets (c : Context) (bindings : List (Var × Expr)) (rest : Code) (s : Scope)
    (m : Machine) :
    (lets bindings rest).run c s m =
      rest.run c
        { s with vars := bindings.foldl (fun ρ (v, e) => ρ.set v (e.eval c ρ)) s.vars } m := by
  induction bindings generalizing s with
  | nil => rfl
  | cons binding bindings ih =>
    obtain ⟨v, e⟩ := binding
    simp only [lets, List.foldr_cons, run, List.foldl_cons] at ih ⊢
    exact ih _

/-- Bindings of other variables leave an expression its value. -/
theorem eval_lets (c : Context) (bindings : List (Var × Expr)) {e : Expr}
    (apart : bindings.all (fun (v, _) => !e.free.contains v) = true) (ρ : Vars) :
    e.eval c (bindings.foldl (fun ρ (v, e) => ρ.set v (e.eval c ρ)) ρ) = e.eval c ρ := by
  induction bindings generalizing ρ with
  | nil => rfl
  | cons binding bindings ih =>
    obtain ⟨v, x⟩ := binding
    simp only [List.all_cons, Bool.and_eq_true] at apart
    rw [List.foldl_cons, ih apart.2]
    apply Expr.eval_congr
    intro u hu
    have other : u ≠ v := by
      rintro rfl
      simp [hu] at apart
    simp [Vars.set, other]

/-- Code that leads with a check after bindings is the bindings, then the
check reverting as `revert 0 0` does. -/
theorem run_leading (c : Context) {code : Code} {bindings : List (Var × Expr)} {failure : Expr}
    {after : Code} (found : leading code = some (bindings, failure, after)) (s : Scope)
    (m : Machine) :
    code.run c s m =
      (lets bindings (branch failure (revert (.lit 0) (.lit 0)) after)).run c s m := by
  induction code generalizing bindings s with
  | let_ v e rest ih =>
    simp only [leading, Option.map_eq_some_iff] at found
    obtain ⟨⟨bindings', failure', after'⟩, inner, same⟩ := found
    cases same
    simp only [run, lets, List.foldr_cons]
    exact ih inner _
  | branch condition nonzero zero =>
    simp only [leading, Option.map_eq_some_iff] at found
    obtain ⟨⟨failure', after'⟩, checked, same⟩ := found
    cases same
    rw [run_check c checked]
    simp only [lets, List.foldr_nil, run, Expr.eval, hit_nothing, Bool.false_eq_true, ite_false]
    rw [Memory.read_zero]
  | _ => simp [leading] at found

/-- A check joined with the check its code leads with does what the check
did. -/
theorem run_joined (c : Context) {failure : Expr} {after alone : Code}
    (checked : ∀ s m, alone.run c s m =
      if failure.eval c s.vars ≠ 0 then .reverted ⟨#[]⟩ else after.run c s m)
    (s : Scope) (m : Machine) : (joined failure after alone).run c s m = alone.run c s m := by
  unfold joined
  split
  next bindings next rest found =>
    split
    next apart =>
      rw [run_lets, checked, run_leading c found, run_lets]
      simp only [run, Expr.either_eval, Expr.eval, hit_nothing,
        Bool.false_eq_true, ite_false, Memory.read_zero]
      by_cases f : failure.eval c s.vars = 0#256 <;>
        simp [f, BitVec.or_eq_zero_iff, eval_lets c bindings apart]
    next => rfl
  next => rfl

/-- Fused code does what the code did. -/
theorem run_fuse (c : Context) (code : Code) (s : Scope) (m : Machine) :
    code.fuse.run c s m = code.run c s m := by
  induction code generalizing s m with
  | branch condition nonzero zero ihn ihz =>
    have same : condition.test.eval c s.vars = 0 ↔ condition.eval c s.vars = 0 :=
      Expr.test_zero c s.vars condition
    simp only [fuse]
    split
    next failure after found =>
      rw [run_joined c (run_check c found)]
      simp only [run, ne_eq, same, ihn, ihz]
    next => simp only [run, ne_eq, same, ihn, ihz]
  | _ => simp only [fuse, run, *]

end Code
end Omegyu.Ir
