import Omegyu.Std.Crypto.Groth16.BLS12381
import Omegyu.Std.Crypto.Groth16.Correct

/-!
# BLS12-381 refinement

The offset has weight one. The native MSM verifies subgroup membership
when it computes −A. Both operations use the ABI layout directly.

Weighting the offset by two or multiplying A by r − 2 broke
`Implements.correct`.
-/

namespace Omegyu.Std.Groth16.BLS12381

open Precompile Precompile.BLS12381

/-- Partial operations allow malformed points to have no result. -/
structure Arithmetic (GT : Type) where
  msm : List (Base × U256) → Option Base
  product : List (Base × Twist) → Option GT

variable {ι : Operand} {GT : Type} [DecidableEq GT] {n : Nat} {ops : Arithmetic GT}
  {c : Context} {s : State}

def Arithmetic.model (ops : Arithmetic GT) : Groth16.Arithmetic .bls12381 GT where
  linear offset terms := ops.msm ((offset, 1) :: terms)
  inverse a := ops.msm [(a, order - 1)]
  product := ops.product

/-- Multiplication by r − 1 negates a subgroup point. The pairing test
checks equality by multiplying the inverse of the left side by the right. -/
structure Implements (ops : Arithmetic GT) (c : Context) (s : State) : Prop where
  msm : ∀ {xs p}, ops.msm xs = some p →
    c.oracle.staticCall ⟨c.toEnv, Internal.grant .g1Msm xs.length⟩ 12
      (Bytes.unpack (xs.flatMap fun (a, k) => baseWords a ++ [k])) s =
        (true, Bytes.unpack (baseWords p))
  inverse : ∀ {a b value}, ops.product [(a, b)] = some value →
    ∃ neg, ops.msm [(a, order - 1)] = some neg
  pairing : ∀ {a b neg pairs left right}, ops.msm [(a, order - 1)] = some neg →
    ops.product [(a, b)] = some left → ops.product pairs = some right →
    c.oracle.staticCall ⟨c.toEnv, Internal.grant .blsPairing (pairs.length + 1)⟩ 15
      (Bytes.unpack (((neg, b) :: pairs).flatMap fun (p, q) => baseWords p ++ twistWords q)) s =
        (true, Bytes.ofWord (if left = right then 1 else 0))

private theorem encoded {A B : Type} {t u : Ty} [Value A t] [Value B u]
    {xs : List (Expr Ty.denote t × Expr Ty.denote u)} {as : List (A × B)}
    (h : ReadsPairs c xs as) :
    PairWords c xs (as.flatMap fun (a, b) => t.encode (toVal a) ++ u.encode (toVal b)) := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons head.1 head.2 ih

private theorem msm_ok (oracle : Implements ops c s)
    {xs : List (G1 Ty.denote × Expr Ty.denote .u256)} {ts : List (Base × U256)}
    {p : Base} (ne : xs ≠ []) (terms : ReadsPairs c xs ts) (computed : ops.msm ts = some p) :
    Returns c s (g1Msm (ι := ι) xs ne) (IsG1 c p) := by
  refine point1_ok (terms := xs.length) ((encoded terms).encoded rfl rfl) ?_
  rw [terms.length]
  exact oracle.msm computed

/-- The native calls realize the Groth16 primitives on valid inputs. -/
theorem Implements.correct (oracle : Implements ops c s) : Correct ops.model c s where
  validate _ _ := Returns.pure trivial
  linear offset pairs computed :=
    msm_ok oracle (by simp) (.cons ⟨offset, rfl⟩ pairs) computed
  inverse _ ha left := by
    obtain ⟨neg, inverse⟩ := oracle.inverse left
    exact ⟨neg, inverse, msm_ok oracle (by simp) (.cons ⟨ha, rfl⟩ .nil) inverse⟩
  pairing ne minus lhs rhs pairs := by
    have reply := oracle.pairing minus lhs rhs
    refine truth_ok (terms := _) ((encoded pairs).encoded rfl rfl) ?_
    erw [pairs.length]
    simp only [List.length_cons, decide_eq_true_eq]
    exact reply

end Omegyu.Std.Groth16.BLS12381
