import Omegyu.Std.Finance.Lending.Risk
import Omegyu.Std.Math.Law
import Omegyu.Logic.Simp

/-! # Conservative borrowing capacity and liquidation rewards

Mutations with a passing control on 2026-12-14. A WAD price divisor
broke `credit_ok`. Rounding debt down broke `owed_ok`. Inverting either
health comparison or allowing zero price broke `check_ok`. Choosing
the cap by equality broke `incentive_ok`. Waiving the final payment
or dropping the last live unit broke `remaining_ok`. Swapping the
input check, admitting dust, rounding the initial conversion or the
final output in either direction against the pool, or rounding down
the exact seizure cost broke `auction_ok`, the premise for the bound on
the reward. A separate intermediate reward rounding change timed out
and is excluded.
-/

namespace Omegyu.Std.Lending.Risk

open Interest

def ceil (x y : Nat) := (x + (y - 1)) / y

def capacity (pledge price lltv : Nat) := pledge * price / 10 ^ 36 * lltv / 10 ^ 18

def incentiveFactor (lltv : Nat) :=
  let discount := 300000000000000000 * (10 ^ 18 - lltv) / 10 ^ 18
  min (10 ^ 18 * 10 ^ 18 / (10 ^ 18 - discount)) 1150000000000000000

theorem incentive_bounds (lltv : Nat) :
    10 ^ 18 ≤ incentiveFactor lltv ∧ incentiveFactor lltv ≤ 1150000000000000000 := by
  have upper : 300000000000000000 * (10 ^ 18 - lltv) / 10 ^ 18 ≤ 300000000000000000 := by
    have le := Nat.mul_le_mul_left 300000000000000000 (Nat.sub_le (10 ^ 18) lltv)
    exact Nat.le_trans (Nat.div_le_div_right le) (Nat.le_of_eq (Nat.mul_div_cancel _ (by decide)))
  unfold incentiveFactor
  dsimp only
  refine ⟨Nat.le_min.mpr ⟨?_, by decide⟩, Nat.min_le_right _ _⟩
  rw [Nat.le_div_iff_mul_le (by omega)]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

variable {ι : Operand} {c : Context} {s post : State} {ρ : Ty} {r : ρ.denote}
  {lltv price debt total shares collateral paid liability : U256}

theorem owed_ok {x : U256}
    (ok : (owed (.var shares) (.var debt) (.var total)).eval c = .ok x) :
    x.toNat = ceil (shares.toNat * debt.toNat) total.toNat := by
  simp only [owed, evm_simp] at ok
  simp at ok
  rcases ok with ⟨rfl, rfl⟩ | ⟨_, h⟩
  · simp [ceil]
    by_cases zero : total.toNat = 0
    · simp [zero]
    · exact Nat.div_eq_of_lt (by omega) |>.symm
  · exact (Math.mulDivUp_ok rfl rfl rfl h).2

theorem credit_ok {x : U256} {l : Expr Ty.denote .u256} (arg : l.eval c = .ok lltv)
    (ok : (credit (.var collateral) (.var price) l).eval c = .ok x) :
    x.toNat = capacity collateral.toNat price.toNat lltv.toNat := by
  unfold credit at ok
  cases h : (Math.mulDiv (.var collateral) (.var price) (.const (toVal scale))).eval c with
  | error f =>
    rw [Math.mulDiv] at ok
    simp only [Expr.widen, Expr.eval, h, Except.error_bind] at ok
    contradiction
  | ok v =>
    rw [(Math.mulDiv_ok h arg rfl ok).2, (Math.mulDiv_ok rfl rfl rfl h).2]
    rfl

theorem incentive_ok {k : Expr Ty.denote .u256 → Stmt Ty.denote ι ρ} {l : Expr Ty.denote .u256}
    (arg : l.eval c = .ok lltv)
    (ok : (incentive l ρ k).run c s = .ok (r, post)) :
    ∃ bonus : U256, bonus.toNat = incentiveFactor lltv.toNat ∧
      (k (.var bonus)).run c s = .ok (r, post) := by
  have word (x : U256) : toVal x = x := rfl
  simp only [incentive, evm_simp, arg, word] at ok
  simp at ok
  obtain ⟨_, ⟨b1, rfl⟩, discount, d, _, ⟨b2, rfl⟩, uncapped, h, y, choice, run⟩ := ok
  refine ⟨y, ?_, run⟩
  have margin : (wad - lltv).toNat = wad.toNat - lltv.toNat := by bv_omega
  have denom : (wad - discount).toNat = wad.toNat - discount.toNat := by bv_omega
  have price : incentiveFactor lltv.toNat = min uncapped.toNat maximum.toNat := by
    rw [(Math.mulDiv_ok rfl rfl rfl h).2, denom, (Math.mulDiv_ok rfl rfl rfl d).2, margin]
    rfl
  rw [price]
  rcases choice with ⟨le, rfl⟩ | ⟨gt, rfl⟩
  · exact (Nat.min_eq_left (BitVec.le_def.mp le)).symm
  · exact (Nat.min_eq_right (Nat.le_of_lt (BitVec.lt_def.mp gt))).symm

theorem check_ok {liquidating : Bool} {k : Unit → Stmt Ty.denote ι ρ}
    {l : Expr Ty.denote .u256} (arg : l.eval c = .ok lltv)
    (ok : (check liquidating (.var collateral) (.var price) l (.var liability) ρ k).run c s =
      .ok (r, post)) :
    0 < price ∧ (liquidating = true ↔
      capacity collateral.toNat price.toNat lltv.toNat < liability.toNat) ∧
      (k ()).run c s = .ok (r, post) := by
  cases liquidating <;> simp only [check, evm_simp] at ok <;> simp at ok <;>
    simp only [evm_simp] at ok <;> simp at ok
  all_goals
    obtain ⟨pos, x, cost, bound, run⟩ := ok
    refine ⟨pos, ?_, run⟩
    rw [← credit_ok arg cost]
    simp <;> bv_omega

/-- Fully discharged debt is equivalent to an empty share ledger.
Rounding a partial payment up to the last unit leaves at most that unit
as extra cash and never creates an unfunded claim. -/
theorem remaining_ok {k : Expr Ty.denote .u256 → Stmt Ty.denote ι ρ}
    {payment : Expr Ty.denote .u256}
    (positive : 0 < debt ∨ shares = 0) (value : payment.eval c = .ok paid)
    (ok : (remaining (.var debt) payment (.var shares) ρ k).run c s = .ok (r, post)) :
    ∃ left : U256, paid ≤ debt ∧ (left = 0 ↔ shares = 0) ∧ left ≤ debt ∧
      debt.toNat ≤ left.toNat + paid.toNat ∧ left.toNat + paid.toNat ≤ debt.toNat + 1 ∧
      (paid < debt → left.toNat + paid.toNat = debt.toNat) ∧ (k (.var left)).run c s = .ok (r, post) := by
  simp only [remaining, evm_simp, value] at ok
  simp at ok
  obtain ⟨le, full, left, result, run⟩ := ok
  rcases result with ⟨hz, rfl⟩ | ⟨hn, (⟨less, _, rfl⟩ | ⟨ge, rfl⟩)⟩
  · have eq := (full.resolve_left (fun ne => ne hz)).2
    subst paid
    subst shares
    exact ⟨0, le, by simp, by bv_omega, by simp, by simp, by bv_omega, run⟩
  · have exactPay : (debt - paid).toNat + paid.toNat = debt.toNat := by bv_omega
    refine ⟨debt - paid, le, ?_, by bv_omega, Nat.le_of_eq exactPay.symm, by omega, fun _ => exactPay, run⟩
    change shares ≠ 0 at hn
    exact iff_of_false (by bv_omega) hn
  · change shares ≠ 0 at hn
    have pos := positive.resolve_right hn
    exact ⟨1, le, iff_of_false (by decide) hn, by bv_omega, by bv_omega, by bv_omega, by bv_omega, run⟩

def reward (shares debt total bonus price : Nat) :=
  shares * debt / total * bonus / 10 ^ 18 * 10 ^ 36 / price

def charge (seized debt total bonus price : Nat) :=
  ceil (ceil (ceil (seized * price) (10 ^ 36) * 10 ^ 18) bonus * total) debt

structure Auction (a b price bonus debt total x y : U256) : Prop where
  positive : 0 < x ∧ 0 < y
  priceRule :
    (a = 0 ∧ b = y ∧ x.toNat = reward y.toNat debt.toNat total.toNat bonus.toNat price.toNat) ∨
    (b = 0 ∧ a = x ∧ y.toNat = charge x.toNat debt.toNat total.toNat bonus.toNat price.toNat)

theorem auction_ok {a b bonus : U256}
    {k : Shares.Amounts.Expr Ty.denote → Stmt Ty.denote ι ρ}
    (ok : (auction (.var a) (.var b) (.var price) (.var bonus) (.var debt) (.var total)
      ρ k).run c s = .ok (r, post)) :
    ∃ x y, Auction a b price bonus debt total x y ∧
      (k (.var (x, y, ()))).run c s = .ok (r, post) := by
  simp only [auction, bind] at ok
  simp only [Shares.Amounts.Expr.mk, Shares.Amounts.Expr.assets, Shares.Amounts.Expr.shares,
    evm_simp, Values.get] at ok
  simp at ok
  obtain ⟨one, x, y, _, _, cases, pos, run⟩ := ok
  rcases cases with ⟨ha, _, value, _, reward, rest⟩ | ⟨ha, _, value, _, charge, rest⟩
  all_goals obtain ⟨_, last, ⟨rfl, rfl⟩, rfl⟩ := rest
  · refine ⟨_, _, ⟨pos, .inl ⟨ha, rfl, ?_⟩⟩, run⟩
    rw [(Math.mulDiv_ok rfl rfl rfl last).2, (Math.mulDiv_ok rfl rfl rfl reward).2,
      (Math.mulDiv_ok rfl rfl rfl value).2]
    rfl
  · have hb : b = 0#256 := Classical.byContradiction fun h => one (iff_of_false ha h)
    refine ⟨_, _, ⟨pos, .inr ⟨hb, rfl, ?_⟩⟩, run⟩
    rw [(Math.mulDivUp_ok rfl rfl rfl last).2, (Math.mulDivUp_ok rfl rfl rfl charge).2,
      (Math.mulDivUp_ok rfl rfl rfl value).2]
    rfl

private theorem covers (n d : Nat) (pos : 0 < d) : n ≤ ceil n d * d := by
  have total := Nat.div_add_mod (n + (d - 1)) d
  have small := Nat.mod_lt (n + (d - 1)) pos
  rw [Nat.mul_comm] at total
  unfold ceil
  omega

/-- In either quotation mode the oracle value seized is bounded by
the actual repayment times the announced incentive. -/
theorem Auction.reward_bound {a b bonus x y : U256} (q : Auction a b price bonus debt total x y)
    (live : 0 < total.toNat) (owed : 0 < debt.toNat) (positive : 0 < bonus.toNat)
    (cost : paid.toNat = ceil (y.toNat * debt.toNat) total.toNat) :
    x.toNat * price.toNat * 10 ^ 18 ≤ paid.toNat * bonus.toNat * 10 ^ 36 := by
  have covered : y.toNat * debt.toNat ≤ paid.toNat * total.toNat := by
    rw [cost]; exact covers _ _ live
  rcases q.priceRule with ⟨_, _, amount⟩ | ⟨_, _, amount⟩
  · have base : y.toNat * debt.toNat / total.toNat ≤ paid.toNat :=
      Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ _) covered) live
    rw [amount, reward]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) ?_
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.div_mul_le_self _ _)
      (Nat.mul_le_mul_right _ base))
  · let units := ceil (x.toNat * price.toNat) (10 ^ 36)
    let due := ceil (units * 10 ^ 18) bonus.toNat
    have unitsPaid : due ≤ paid.toNat := by
      apply Nat.le_of_mul_le_mul_right _ live
      apply Nat.le_trans _ covered
      rw [amount]
      exact covers _ _ owed
    have value : units * 10 ^ 18 ≤ paid.toNat * bonus.toNat :=
      Nat.le_trans (covers _ _ positive) (Nat.mul_le_mul_right _ unitsPaid)
    refine Nat.le_trans (Nat.mul_le_mul_right _ (covers _ (10 ^ 36) (by decide))) ?_
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ value

end Omegyu.Std.Lending.Risk
