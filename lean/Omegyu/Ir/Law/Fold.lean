import Omegyu.Data.Word.Law
import Omegyu.Ir.Pass.Fold

/-!
# Folding keeps what code does

Folded code ends every call as the code did, from every machine and in
every scope: `Code.run_fold`.

Mutations of `Pass/Fold.lean`, each made, seen to be rejected here and
undone after checking the proof failures.

| Mutation | Rejected at |
|---|---|
| a remainder by `2^k` masks with `2^k`, not `2^k - 1` | `Expr.step2_eval` |
| `x + x` is `x` | `Expr.step2_eval` |
| a branch on a constant keeps the arm not taken | `Code.run_prune` |
| zero of a difference tests order instead of equality | `Expr.step1_eval` |
| intersect zero tests using XOR, or replace less than one with NOT | `Expr.step2_eval` |
-/

namespace Omegyu.Ir

/-- A power of two is two to its exponent. -/
theorem log2?_eq {w : U256} {k : Nat} (found : log2? w = some k) : w.toNat = 2 ^ k := by
  simp only [log2?] at found
  split at found
  · cases found; assumption
  · cases found

private theorem log2?_toNat {w : U256} {k : Nat} (found : log2? w = some k) :
    (BitVec.ofNat 256 k).toNat = k := by
  have small : 2 ^ k < 2 ^ 256 := log2?_eq found ▸ w.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans Nat.lt_two_pow_self small)]

private theorem log2?_ne_zero {w : U256} {k : Nat} (found : log2? w = some k) : w ≠ 0 := by
  intro zero
  have power : (0 : U256).toNat = 2 ^ k := zero ▸ log2?_eq found
  exact Nat.ne_of_lt (Nat.two_pow_pos k) power

private theorem log2?_lt {w : U256} {k : Nat} (found : log2? w = some k) : k < 256 :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (log2?_eq found ▸ w.isLt)

private theorem mul_log2 (x : U256) {w : U256} {k : Nat} (found : log2? w = some k) :
    Op2.mul.eval x w = Op2.shl.eval (BitVec.ofNat 256 k) x := by
  apply BitVec.eq_of_toNat_eq
  simp only [Op2.eval]
  rw [log2?_toNat found, ite_eq_left (log2?_lt found), BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, log2?_eq found]

private theorem mul_log2_left (x : U256) {w : U256} {k : Nat} (found : log2? w = some k) :
    Op2.mul.eval w x = Op2.shl.eval (BitVec.ofNat 256 k) x := by
  rw [← mul_log2 x found]
  exact BitVec.mul_comm w x

private theorem div_log2 (x : U256) {w : U256} {k : Nat} (found : log2? w = some k) :
    Op2.div.eval x w = Op2.shr.eval (BitVec.ofNat 256 k) x := by
  simp only [Op2.eval]
  rw [ite_eq_right (log2?_ne_zero found)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, log2?_toNat found, Nat.shiftRight_eq_div_pow,
    log2?_eq found]

private theorem mod_log2 (x : U256) {w : U256} {k : Nat} (found : log2? w = some k) :
    Op2.mod.eval x w = Op2.and.eval x (w - 1) := by
  simp only [Op2.eval]
  rw [ite_eq_right (log2?_ne_zero found)]
  have one : 1 ≤ w := by
    rw [BitVec.le_def, log2?_eq found]
    exact Nat.one_le_two_pow
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_and, BitVec.toNat_sub_of_le one, log2?_eq found]
  simp [Nat.and_two_pow_sub_one_eq_mod]

private theorem not_zero_eq_allOnes : (~~~0 : U256) = BitVec.allOnes 256 := BitVec.not_zero

namespace Expr

/-- A comparison is 1 or 0. -/
theorem flag_eval (c : Context) (ρ : Vars) {e : Expr} (flag : e.flag = true) :
    e.eval c ρ = 0 ∨ e.eval c ρ = 1 := by
  have bool (b : Bool) : ofBool b = 0 ∨ ofBool b = 1 := by cases b <;> simp [ofBool]
  cases e with
  | un op x => cases op <;> first | exact bool _ | simp [Expr.flag] at flag
  | bin op x y => cases op <;> first | exact bool _ | simp [Expr.flag] at flag
  | _ => simp [Expr.flag] at flag

/-- A root simplification of one operand keeps the value. -/
theorem step1_eval (c : Context) (ρ : Vars) (op : Op1) (x : Expr) :
    (step1 op x).eval c ρ = op.eval (x.eval c ρ) := by
  unfold step1
  split
  · rfl
  · split
    · next h =>
      simp only [eval, Op1.eval]
      rcases flag_eval c ρ h with e | e <;> rw [e] <;> decide
    · rfl
  · simp only [eval, Op1.eval, BitVec.not_not]
  · rename_i x y
    have h : x.eval c ρ - y.eval c ρ = 0#256 ↔ x.eval c ρ = y.eval c ρ := U256.sub_eq_zero _ _
    simp [eval, Op1.eval, Op2.eval, ofBool, h]
  · simp [eval, Op1.eval, Op2.eval, ofBool, BitVec.xor_eq_zero_iff]
  · rfl

/-- Both words fit the same unsigned width exactly when their bitwise
union fits that width. This requires a power-of-two bound. -/
private theorem both_lt (x y : U256) {a : U256} {k : Nat} (bound : log2? a = some k) :
    Op2.lt.eval (x ||| y) a = (Op2.lt.eval x a &&& Op2.lt.eval y a) := by
  have iff : (x ||| y) < a ↔ x < a ∧ y < a := by
    simp only [BitVec.lt_def, BitVec.toNat_or, log2?_eq bound]
    exact ⟨fun h => ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩,
      fun h => Nat.or_lt_two_pow h.1 h.2⟩
  by_cases hx : x < a <;> by_cases hy : y < a <;> simp [Op2.eval, iff, hx, hy, ofBool]

private theorem both_zero (x y : U256) :
    Op1.iszero.eval (x ||| y) = (Op1.iszero.eval x &&& Op1.iszero.eval y) := by
  by_cases hx : x = 0#256 <;> by_cases hy : y = 0#256 <;>
    simp [Op1.eval, ofBool, BitVec.or_eq_zero_iff, hx, hy]

/-- A root simplification of two operands keeps the value. -/
theorem step2_eval (c : Context) (ρ : Vars) (op : Op2) (x y : Expr) :
    (step2 op x y).eval c ρ = op.eval (x.eval c ρ) (y.eval c ρ) := by
  unfold step2
  split
  all_goals repeat' split
  -- Each rule holds by reduction, by a law of a power of two, or by a law of words.
  all_goals
    first
    | rfl
    | exact both_zero _ _
    | (subst_vars; exact both_lt _ _ ‹log2? _ = some _›)
    | (simp only [eval]
       first
       | rw [mul_log2 _ ‹log2? _ = some _›]
       | rw [mul_log2_left _ ‹log2? _ = some _›]
       | rw [div_log2 _ ‹log2? _ = some _›]
       | rw [mod_log2 _ ‹log2? _ = some _›])
    | (subst_vars
       simp only [eval, Op1.eval, Op2.eval, not_zero_eq_allOnes,
         BitVec.and_allOnes, BitVec.allOnes_and, BitVec.or_allOnes, BitVec.allOnes_or,
         BitVec.xor_allOnes, BitVec.allOnes_xor]
       done)
    | (subst_vars
       simp [eval, Op1.eval, Op2.eval, ofBool, BitVec.lt_one_iff (by decide : 0 < 256),
         BitVec.add_assoc, BitVec.and_assoc, BitVec.or_assoc,
         BitVec.xor_assoc])

/-- A root simplification of three operands keeps the value. -/
theorem step3_eval (c : Context) (ρ : Vars) (op : Op3) (x y z : Expr) :
    (step3 op x y z).eval c ρ = op.eval (x.eval c ρ) (y.eval c ρ) (z.eval c ρ) := by
  unfold step3
  split <;> rfl

/-- A folded expression has the value of the expression. -/
theorem fold_eval (c : Context) (ρ : Vars) (e : Expr) : e.fold.eval c ρ = e.eval c ρ := by
  induction e with
  | lit | var | env => rfl
  | input op offset ih => simp only [fold, eval, ih]
  | un op x ih => rw [fold, step1_eval, ih]; rfl
  | bin op x y ihx ihy => rw [fold, step2_eval, ihx, ihy]; rfl
  | tern op x y z ihx ihy ihz => rw [fold, step3_eval, ihx, ihy, ihz]; rfl

end Expr

namespace Code

private theorem map_eval (c : Context) (f : Expr → Expr)
    (same : ∀ (ρ : Vars) (e : Expr), (f e).eval c ρ = e.eval c ρ) (ρ : Vars) (es : List Expr) :
    (es.map f).map (·.eval c ρ) = es.map (·.eval c ρ) := by
  simp [List.map_map, Function.comp_def, same]

/-- Code whose expressions are replaced by ones of the same value does
the same. -/
theorem run_mapExprs (c : Context) (f : Expr → Expr)
    (same : ∀ (ρ : Vars) (e : Expr), (f e).eval c ρ = e.eval c ρ) (code : Code) (s : Scope)
    (m : Machine) : (code.mapExprs f).run c s m = code.run c s m := by
  induction code generalizing s m with
  | create _ _ _ _ salt _ _ => cases salt <;> simp only [mapExprs, run, Option.map, *]
  | _ => simp only [mapExprs, run, map_eval c f same, *]

/-- Code without the branches a constant never takes does the same. -/
theorem run_prune (c : Context) (code : Code) (s : Scope) (m : Machine) :
    code.prune.run c s m = code.run c s m := by
  induction code generalizing s m with
  | branch condition nonzero zero ihn ihz =>
    cases condition with
    | lit w =>
      by_cases h : w = 0 <;>
        simp only [prune, run, Expr.eval, ne_eq, h, not_true_eq_false, not_false_eq_true, ihn, ihz,
          ite_true, ite_false]
    | _ => simp only [prune, run, ihn, ihz]
  | _ => simp only [prune, run, *]

/-- Folded code does what the code did. -/
theorem run_fold (c : Context) (code : Code) (s : Scope) (m : Machine) :
    code.fold.run c s m = code.run c s m := by
  rw [fold, run_prune, run_mapExprs c Expr.fold (fun ρ e => Expr.fold_eval c ρ e)]

end Code
end Omegyu.Ir
