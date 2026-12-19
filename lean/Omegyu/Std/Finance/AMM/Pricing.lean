import Omegyu.Std.Finance.AMM.Curve
import Omegyu.Std.Immutable
import Omegyu.Std.Finance.AMM.Stable.Law
import Omegyu.Std.Math.Law
import Omegyu.Logic.Simp

/-! # Price and reserve bounds for both curves -/

namespace Omegyu.Std.AMM

def pair (c : Context) : Pair := c.immutable Pair

def output (input x y : Nat) : Nat := input * 997 * y / (x * 1000 + input * 997)

/-- The largest whole output compatible with the fee-adjusted invariant. -/
theorem exact_price (input x y : Nat) (pos : 0 < x) :
    let cost := x * 1000 + input * 997
    output input x y * cost ≤ input * 997 * y ∧
    input * 997 * y < (output input x y + 1) * cost := by
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  rw [Nat.mul_comm (_ + 1)]
  exact Nat.lt_mul_div_succ _ (by omega)

theorem invariant {input x y out : Nat} (priced : out = output input x y) :
    x * y ≤ (x + input) * (y - out) := by
  have fee : (x * 1000 + input * 997) * out ≤ input * 997 * y := by
    rw [Nat.mul_comm _ out, priced]
    exact Nat.div_mul_le_self _ _
  have bound : x * 1000 * y ≤ (x * 1000 + input * 997) * (y - out) := by
    rw [Nat.mul_sub, Nat.add_mul]
    exact Nat.le_sub_of_add_le (Nat.add_le_add_left fee _)
  have enough := Nat.le_trans bound (Nat.mul_le_mul_right (y - out)
    (show x * 1000 + input * 997 ≤ (x + input) * 1000 by omega))
  rw [Nat.mul_right_comm x, Nat.mul_right_comm (x + input)] at enough
  exact Nat.le_of_mul_le_mul_right enough (by decide)

theorem rounded_up {liquidity reserve supply amount : Nat} (pos : 0 < supply)
    (priced : amount = (liquidity * reserve + (supply - 1)) / supply) :
    liquidity * reserve ≤ amount * supply ∧ amount * supply < liquidity * reserve + supply := by
  subst amount
  have rem := Nat.mod_lt (liquidity * reserve + (supply - 1)) pos
  have sum := Nat.div_add_mod (liquidity * reserve + (supply - 1)) supply
  rw [Nat.mul_comm supply] at sum
  omega

theorem product_ok {ι : Operand} {c : Context} {s post : State} {input x y : U256}
    {out : U256}
    (ok : (productQuote (ι := ι) (.var input) (.var x) (.var y)).toStmt.run c s =
      .ok (out, post)) :
    out.toNat = output input.toNat x.toNat y.toNat ∧ post = s := by
  simp only [productQuote, Code.toStmt, bind, pure] at ok
  simp only [evm_simp] at ok
  simp at ok
  obtain ⟨_, ⟨net, rfl⟩, _, ⟨gross, rfl⟩, _, ⟨total, rfl⟩, _, math, rfl, rfl⟩ := ok
  refine ⟨?_, rfl⟩
  have price := (Math.mulDiv_ok rfl rfl rfl math).2
  rw [price, BitVec.toNat_add, Nat.mod_eq_of_lt total]
  have a : (input * 997#256).toNat = input.toNat * 997 := by
    rw [BitVec.toNat_mul]
    exact Nat.mod_eq_of_lt net
  have b : (x * 1000#256).toNat = x.toNat * 1000 := by
    rw [BitVec.toNat_mul]
    exact Nat.mod_eq_of_lt gross
  rw [a, b]
  rfl

variable {ι : Operand} {c : Context} {s post : State} {ρ : Ty} {z : ρ.denote}
  {k : Unit → Stmt Ty.denote ι ρ} {a x y input depth amount : U256}

theorem Curve.validate_iff (p : Curve) :
    (Curve.validate (.var (toVal p)) ρ k).run c s = .ok (z, post) ↔
      p.Valid ∧ (k ()).run c s = .ok (z, post) := by
  simp only [Curve.validate, Curve.Expr.amplification, Curve.Expr.scaleX, Curve.Expr.scaleY,
    evm_simp, Values.get]
  simp
  rw [Curve.Valid]
  change (p.amplification ≤ maxAmp ∧ (0 < p.scaleX ∧ p.scaleX ≤ stableCap) ∧
    (0 < p.scaleY ∧ p.scaleY ≤ stableCap) ∧ (p.scaleX = 1 ∨ p.scaleX ≠ 1 ∧ p.scaleY = 1) ∧
    (p.amplification ≠ 0 ∨ p.amplification = 0 ∧ p.scaleX = 1 ∧ p.scaleY = 1) ∧ _) ↔ _
  constructor
  · rintro ⟨limit, sx, sy, one, product, run⟩
    refine ⟨⟨limit, sx, sy, one.imp_right And.right, fun h => ?_⟩, run⟩
    exact (product.resolve_left (fun ne => ne h)).2
  · rintro ⟨⟨limit, sx, sy, one, product⟩, run⟩
    refine ⟨limit, sx, sy, ?_, ?_, run⟩
    · by_cases left : p.scaleX = 1
      · exact .inl left
      · exact .inr ⟨left, one.resolve_left left⟩
    · by_cases zero : p.amplification = 0
      · exact .inr ⟨zero, product zero⟩
      · exact .inl zero

def Fits (p : Curve) (d : Side) (x : U256) : Prop :=
  x ≤ cap ∧ (p.amplification ≠ 0 → x.toNat * (p.scale d).toNat ≤ stableCap.toNat)

theorem scale_eval (d : Side) :
    (d.scale (Pair.Expr.curve (.var ((Ty.of Pair).decode c.immutables)))).eval c =
      .ok ((pair c).curve.scale d) := by cases d <;> rfl

theorem amp_eval :
    (Curve.Expr.amplification (Pair.Expr.curve (.var ((Ty.of Pair).decode c.immutables)))).eval c =
      .ok (pair c).curve.amplification := rfl

theorem size_ok {d : Side} {k : Unit → Stmt Ty.denote Pair ρ}
    (ok : (checkSize d (.var a) ρ k).run c s = .ok (z, post)) :
    Fits (pair c).curve d a ∧ (k ()).run c s = .ok (z, post) := by
  simp only [checkSize, bind] at ok
  simp only [amp_eval, evm_simp, scale_eval] at ok
  simp at ok
  obtain ⟨capOK, either, ran⟩ := ok
  refine ⟨⟨capOK, fun live => ?_⟩, ran⟩
  obtain ⟨_, _, ⟨fit, rfl⟩, le⟩ := either.resolve_left live
  erw [BitVec.le_def, BitVec.toNat_mul, Nat.mod_eq_of_lt fit] at le
  exact le

def Priced (p : Curve) (side : Side) (input x y depth amount out : U256) :=
  if p.amplification = 0 then
    depth = 0 ∧ amount = 0 ∧ out.toNat = output input.toNat x.toNat y.toNat
  else
    out = amount ∧ Stable.Priced p.amplification.toNat (p.scale side).toNat
      (p.scale side.other).toNat input.toNat x.toNat y.toNat depth.toNat out.toNat

theorem quote_ok {d : Side} {k : Expr Ty.denote .u256 → Stmt Ty.denote Pair ρ}
    (valid : (pair c).curve.Valid)
    (ok : (quote d (.var input) (.var x) (.var y) (.var (depth, amount, ())) ρ k).run c s = .ok (z, post)) :
    ∃ out, Priced (pair c).curve d input x y depth amount out ∧ (k (.var out)).run c s = .ok (z, post) := by
  simp only [quote, bind, pure] at ok
  simp only [Certificate.Expr.depth, Certificate.Expr.output, amp_eval, scale_eval, evm_simp, Values.get] at ok
  simp at ok
  obtain ⟨out, t, result, run⟩ := ok
  rcases result with ⟨zero, ⟨hd, ha⟩, cp⟩ | ⟨live, st⟩
  · obtain ⟨eq, rfl⟩ := product_ok cp
    refine ⟨out, ?_, run⟩
    rw [Priced, ite_eq_left (show (pair c).curve.amplification = 0 from zero)]
    exact ⟨hd, ha, eq⟩
  · have scale : 0 < (pair c).curve.scale d.other := by
      cases d
      · exact valid.2.2.1.1
      · exact valid.2.1.1
    obtain ⟨priced, ret⟩ := Stable.verify_ok scale st
    simp [evm_simp] at ret
    obtain ⟨rfl, rfl⟩ := ret
    refine ⟨_, ?_, run⟩
    rw [Priced, ite_eq_right (show (pair c).curve.amplification ≠ 0 from live)]
    exact ⟨rfl, priced⟩

end Omegyu.Std.AMM
