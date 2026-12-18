import Omegyu.Logic.Result
import Omegyu.Std.Math

/-!
# Laws of arithmetic through wide integers

`mulDiv` is the floor of the exact product over the divisor, as a number:
it fails for a zero divisor and when that floor does not fit a word, and
no product of two words makes it fail.

Changes to the definitions that this proof rejects, each made and undone
on 2026-12-12:

| Change | Rejected by |
|---|---|
| `WideOp.eval` accepts a quotient of `2 ^ 256` | `mulDiv_eval` |
| `mulDiv` multiplies in a word, then widens the product | `mulDiv_eval` |

With a passing control on 2026-12-14, squaring the left operand broke
`mulDiv_eval` and adding the whole divisor broke `mulDivUp_eval`.
Squaring the right product's first factor in place of multiplying by
its second also broke `mulLe_eval` in a separate controlled replay.
These are the evaluation laws used by `mulDiv_ok` and `mulDivUp_ok`.
-/

namespace Omegyu.Std.Math

-- The bounds compare powers of two up to `2 ^ 512`.
set_option exponentiation.threshold 512 in
/-- The value of `mulDiv` on the values of its operands. -/
theorem mulDiv_eval {a b d : Expr Ty.denote .u256} {c : Context} {x y z : U256}
    (ha : a.eval c = .ok x) (hb : b.eval c = .ok y) (hd : d.eval c = .ok z) :
    (mulDiv a b d).eval c =
      if z = 0 then .error (.panic 0x12)
      else if x.toNat * y.toNat / z.toNat < 2 ^ 256 then
        .ok (BitVec.ofNat 256 (x.toNat * y.toNat / z.toNat))
      else .error (.panic 0x11) := by
  have wider : 2 ^ 256 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  have product : x.toNat * y.toNat < 2 ^ 512 :=
    calc x.toNat * y.toNat < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul'' x.isLt y.isLt
      _ = 2 ^ 512 := by rw [← Nat.pow_add]
  simp only [mulDiv, Expr.widen, Expr.eval, ha, hb, hd, UnOp.eval, BinOp.eval, WideOp.eval,
    Integer.toInt, Integer.ofInt, Except.ok_bind, Except.pure_eq, Except.throw_eq]
  simp only [BitVec.toNat_mul, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt product,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt wider), Nat.mod_eq_of_lt (Nat.lt_trans y.isLt wider)]

set_option exponentiation.threshold 512 in
/-- A sum that stays below `2 ^ 512` with one less than a positive addend. -/
private theorem toNat_add_pred (p z : BitVec 512) (pos : 0 < z.toNat)
    (fits : p.toNat + (z.toNat - 1) < 2 ^ 512) :
    (p + (z - 1)).toNat = p.toNat + (z.toNat - 1) := by
  have zlt := z.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  have one : (1 : BitVec 512).toNat = 1 := rfl
  rw [one]
  omega

set_option exponentiation.threshold 512 in
/-- The value of `mulDivUp` on the values of its operands: the quotient
rounded up. -/
theorem mulDivUp_eval {a b d : Expr Ty.denote .u256} {c : Context} {x y z : U256}
    (ha : a.eval c = .ok x) (hb : b.eval c = .ok y) (hd : d.eval c = .ok z) :
    (mulDivUp a b d).eval c =
      if z = 0 then .error (.panic 0x12)
      else if (x.toNat * y.toNat + (z.toNat - 1)) / z.toNat < 2 ^ 256 then
        .ok (BitVec.ofNat 256 ((x.toNat * y.toNat + (z.toNat - 1)) / z.toNat))
      else .error (.panic 0x11) := by
  have wider : 2 ^ 256 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  have xlt := x.isLt
  have ylt := y.isLt
  have zlt := z.isLt
  have product : x.toNat * y.toNat < 2 ^ 512 :=
    calc x.toNat * y.toNat < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul'' x.isLt y.isLt
      _ = 2 ^ 512 := by rw [← Nat.pow_add]
  simp only [mulDivUp, Expr.widen, Expr.eval, ha, hb, hd, UnOp.eval, BinOp.eval, WideOp.eval,
    Integer.toInt, Integer.ofInt, Except.ok_bind, Except.pure_eq, Except.throw_eq]
  by_cases zero : z = 0
  · simp only [zero, ite_true]
  · have pos : 0 < z.toNat := by
      rcases Nat.eq_zero_or_pos z.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) zero
      · exact h
    have bound : x.toNat * y.toNat ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have sum : x.toNat * y.toNat + (z.toNat - 1) < 2 ^ 512 := by
      have : (2 ^ 256 - 1) * (2 ^ 256 - 1) + (2 ^ 256 - 1) < 2 ^ 512 := by decide
      omega
    have wide (w : U256) : (BitVec.ofInt 512 (w.toNat : Int)).toNat = w.toNat := by
      rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans w.isLt wider)]
    rw [toNat_add_pred _ _ (by rw [wide]; exact pos)
      (by rw [BitVec.toNat_mul, wide, wide, wide, Nat.mod_eq_of_lt product]; exact sum)]
    simp only [zero, ite_false, BitVec.toNat_mul, wide, Nat.mod_eq_of_lt product]

variable {a b d : Expr Ty.denote .u256} {c : Context} {x y : U256} {f : Failure}

/-- `mulDiv` fails as its second factor does. -/
theorem mulDiv_error_right (ha : a.eval c = .ok x) (hb : b.eval c = .error f) :
    (mulDiv a b d).eval c = .error f := by
  simp only [mulDiv, Expr.widen, Expr.eval, ha, hb, Except.ok_bind, Except.error_bind, UnOp.eval,
    Except.pure_eq]

/-- `mulDiv` fails as its divisor does. -/
theorem mulDiv_error_divisor (ha : a.eval c = .ok x) (hb : b.eval c = .ok y)
    (hd : d.eval c = .error f) : (mulDiv a b d).eval c = .error f := by
  simp only [mulDiv, Expr.widen, Expr.eval, ha, hb, hd, Except.ok_bind, Except.error_bind,
    UnOp.eval, Except.pure_eq, BinOp.eval, WideOp.eval]

/-- `mulDivUp` fails as its second factor does. -/
theorem mulDivUp_error_right (ha : a.eval c = .ok x) (hb : b.eval c = .error f) :
    (mulDivUp a b d).eval c = .error f := by
  simp only [mulDivUp, Expr.widen, Expr.eval, ha, hb, Except.ok_bind, Except.error_bind,
    UnOp.eval, Except.pure_eq]

/-- `mulDivUp` fails as its divisor does. -/
theorem mulDivUp_error_divisor (ha : a.eval c = .ok x) (hb : b.eval c = .ok y)
    (hd : d.eval c = .error f) : (mulDivUp a b d).eval c = .error f := by
  simp only [mulDivUp, Expr.widen, Expr.eval, ha, hb, hd, Except.ok_bind, Except.error_bind,
    UnOp.eval, Except.pure_eq, BinOp.eval, WideOp.eval]

variable {z r : U256}

theorem mulDiv_ok (ha : a.eval c = .ok x) (hb : b.eval c = .ok y) (hd : d.eval c = .ok z)
    (ok : (mulDiv a b d).eval c = .ok r) :
    z ≠ 0 ∧ r.toNat = x.toNat * y.toNat / z.toNat := by
  rw [mulDiv_eval ha hb hd] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨by assumption, Nat.mod_eq_of_lt (by assumption)⟩

theorem mulDivUp_ok (ha : a.eval c = .ok x) (hb : b.eval c = .ok y) (hd : d.eval c = .ok z)
    (ok : (mulDivUp a b d).eval c = .ok r) :
    z ≠ 0 ∧ r.toNat = (x.toNat * y.toNat + (z.toNat - 1)) / z.toNat := by
  rw [mulDivUp_eval ha hb hd] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨by assumption, Nat.mod_eq_of_lt (by assumption)⟩

set_option exponentiation.threshold 512 in
theorem mulLe_eval {a b p q : Expr Ty.denote .u256} {c : Context} {x y z w : U256}
    (ha : a.eval c = .ok x) (hb : b.eval c = .ok y)
    (hp : p.eval c = .ok z) (hq : q.eval c = .ok w) :
    (mulLe a b p q).eval c = .ok (decide (x.toNat * y.toNat ≤ z.toNat * w.toNat)) := by
  have wider : 2 ^ 256 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  have product (u v : U256) : u.toNat * v.toNat < 2 ^ 512 := by
    rw [show 512 = 256 + 256 by rfl, Nat.pow_add]
    exact Nat.mul_lt_mul'' u.isLt v.isLt
  simp only [mulLe, Expr.wideLe, Expr.widen, Expr.eval, ha, hb, hp, hq, UnOp.eval, BinOp.eval,
    WideOp.eval, Integer.toInt, Integer.ofInt, Except.ok_bind, Except.pure_eq]
  simp only [BitVec.le_def, BitVec.toNat_mul, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt wider), Nat.mod_eq_of_lt (Nat.lt_trans y.isLt wider),
    Nat.mod_eq_of_lt (Nat.lt_trans z.isLt wider), Nat.mod_eq_of_lt (Nat.lt_trans w.isLt wider),
    Nat.mod_eq_of_lt (product x y), Nat.mod_eq_of_lt (product z w)]

end Omegyu.Std.Math
