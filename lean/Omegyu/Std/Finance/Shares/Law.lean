import Omegyu.Std.Math.Law
import Omegyu.Std.Finance.Shares

/-!
# Laws of shares

What the conversions compute, and what their rounding directions give a
pool, as numbers.  `x` is an amount of assets, `s` of shares, `A` and `S`
the pool's totals; the price of a share is `(A + assets) / (S + shares)`
with the virtual balances, compared by cross-multiplication.

* `sharesDown_le`, `lt_sharesDown_succ`, `le_sharesUp`, `assetsDown_le`,
  `lt_assetsDown_succ`: each conversion against the exact ratio.
* `mint_keeps_price`, `burn_keeps_price`: minting no more than the shares
  rounded down, or burning no fewer than the shares rounded up, does not
  lower the price of a share.
* `round_trip`: the shares a deposit mints never cover a withdrawal of more
  than the deposit.
* `deposit_loss`: the shares a deposit mints are worth the deposit less at
  most `1 + (A + assets) / shares`: with a million virtual shares, taking
  `k` assets from a deposit by rounding needs a pool of `(k - 1)` million
  assets, paid in by whoever tries.
* `toSharesDown_eval`, `toSharesUp_eval`,
  `toAssetsDown_eval` and `toAssetsUp_eval` show the
  expressions compute these numbers and fail only with the overflow panic;
  the `_ok` forms read the number off a successful evaluation.

Changing exact minting to round down breaks `toAssetsUp_eval` and
`toAssetsUp_ok`. Rounding down in the numeric specification breaks
`assetsUp_le_iff`. Both mutations were checked with a passing control.

They assume nothing beyond `Virtual`'s positive balances.

Changes these proofs reject, each made and undone on 2026-12-13:

| Change | Rejected by |
|---|---|
| `toSharesUp` through `mulDiv` (rounding down) | `toSharesUp_eval` |
| `toSharesDown` with the totals exchanged | `toSharesDown_eval` |
| `toAssetsDown` without the virtual assets | `toAssetsDown_eval` |
| `sharesDown` rounding up | `sharesDown_le`, `lt_sharesDown_succ`, `toSharesDown_eval` |
| `sharesUp` rounding down | `le_sharesUp`, `toSharesUp_eval` |
| `mulDivUp` adding `d` instead of `d - 1` | `Math.mulDivUp_eval` |
| `mulDivUp` multiplying in a word | `Math.mulDivUp_eval` |
-/

namespace Omegyu.Std.Shares

namespace Virtual

variable (v : Virtual)

/-- The shares rounded down are worth no more than the assets. -/
theorem sharesDown_le (x A S : Nat) :
    v.sharesDown x A S * (A + v.assets.toNat) ≤ x * (S + v.shares.toNat) :=
  Nat.div_mul_le_self _ _

/-- One share more than the shares rounded down is worth more than the
assets. -/
theorem lt_sharesDown_succ (x A S : Nat) :
    x * (S + v.shares.toNat) < (v.sharesDown x A S + 1) * (A + v.assets.toNat) := by
  have pos : 0 < A + v.assets.toNat := Nat.add_pos_right _ v.assetsPos
  unfold sharesDown
  rw [Nat.mul_comm (_ + 1)]
  exact Nat.lt_mul_div_succ _ pos

/-- The shares rounded up are worth no less than the assets. -/
theorem le_sharesUp (x A S : Nat) :
    x * (S + v.shares.toNat) ≤ v.sharesUp x A S * (A + v.assets.toNat) := by
  have pos : 0 < A + v.assets.toNat := Nat.add_pos_right _ v.assetsPos
  unfold sharesUp
  generalize x * (S + v.shares.toNat) = n
  generalize A + v.assets.toNat = d at pos ⊢
  have split := Nat.div_add_mod (n + (d - 1)) d
  have small := Nat.mod_lt (n + (d - 1)) pos
  rw [Nat.mul_comm]
  generalize (n + (d - 1)) / d = q at *
  generalize (n + (d - 1)) % d = r at *
  generalize d * q = e at *
  omega

/-- The assets rounded down are worth no more than the shares. -/
theorem assetsDown_le (s A S : Nat) :
    v.assetsDown s A S * (S + v.shares.toNat) ≤ s * (A + v.assets.toNat) :=
  Nat.div_mul_le_self _ _

/-- One asset more than the assets rounded down is worth more than the
shares. -/
theorem lt_assetsDown_succ (s A S : Nat) :
    s * (A + v.assets.toNat) < (v.assetsDown s A S + 1) * (S + v.shares.toNat) := by
  have pos : 0 < S + v.shares.toNat := Nat.add_pos_right _ v.sharesPos
  unfold assetsDown
  rw [Nat.mul_comm (_ + 1)]
  exact Nat.lt_mul_div_succ _ pos

/-- A budget pays for an exact mint iff depositing it would issue at
least the requested shares. Inverting the pool gives the exit law. -/
theorem assetsUp_le_iff (x s A S : Nat) :
    v.assetsUp s A S ≤ x ↔ s ≤ v.sharesDown x A S := by
  have ha := Nat.add_pos_right A v.assetsPos
  have hs := Nat.add_pos_right S v.sharesPos
  change (s * (A + v.assets.toNat) + (S + v.shares.toNat - 1)) / (S + v.shares.toNat)
    ≤ x ↔ s ≤ x * (S + v.shares.toNat) / (A + v.assets.toNat)
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hs, Nat.succ_mul, Nat.le_div_iff_mul_le ha]
  omega

/-- Minting no more than the shares rounded down for the assets added does
not lower the price of a share. -/
theorem mint_keeps_price (x s A S : Nat) (le : s ≤ v.sharesDown x A S) :
    (A + v.assets.toNat) * (S + s + v.shares.toNat)
      ≤ (A + x + v.assets.toNat) * (S + v.shares.toNat) := by
  have worth : s * (A + v.assets.toNat) ≤ x * (S + v.shares.toNat) :=
    Nat.le_trans (Nat.mul_le_mul_right _ le) (v.sharesDown_le x A S)
  calc (A + v.assets.toNat) * (S + s + v.shares.toNat)
      = (A + v.assets.toNat) * (S + v.shares.toNat) + s * (A + v.assets.toNat) := by
        rw [Nat.add_right_comm, Nat.mul_add, Nat.mul_comm (A + _) s]
    _ ≤ (A + v.assets.toNat) * (S + v.shares.toNat) + x * (S + v.shares.toNat) :=
        Nat.add_le_add_left worth _
    _ = (A + x + v.assets.toNat) * (S + v.shares.toNat) := by
        rw [Nat.add_right_comm A x]
        exact (Nat.add_mul _ _ _).symm

/-- Burning no fewer than the shares rounded up for the assets removed does
not lower the price of a share. -/
theorem burn_keeps_price (x s A S : Nat) (ge : v.sharesUp x A S ≤ s) (covered : x ≤ A)
    (held : s ≤ S) :
    (A + v.assets.toNat) * (S - s + v.shares.toNat)
      ≤ (A - x + v.assets.toNat) * (S + v.shares.toNat) := by
  have worth : x * (S + v.shares.toNat) ≤ s * (A + v.assets.toNat) :=
    Nat.le_trans (v.le_sharesUp x A S) (Nat.mul_le_mul_right _ ge)
  have left : (A + v.assets.toNat) * (S - s + v.shares.toNat)
      = (A + v.assets.toNat) * (S + v.shares.toNat) - s * (A + v.assets.toNat) := by
    rw [show S - s + v.shares.toNat = S + v.shares.toNat - s by omega, Nat.mul_sub,
      Nat.mul_comm (A + _) s]
  have right : (A - x + v.assets.toNat) * (S + v.shares.toNat)
      = (A + v.assets.toNat) * (S + v.shares.toNat) - x * (S + v.shares.toNat) := by
    rw [show A - x + v.assets.toNat = A + v.assets.toNat - x by omega, Nat.sub_mul]
  rw [left, right]
  exact Nat.sub_le_sub_left worth _

/-- The shares minted for `x` assets, in the pool after that deposit, do
not cover a withdrawal of more than `x`. -/
theorem round_trip (x w A S : Nat)
    (covered : v.sharesUp w (A + x) (S + v.sharesDown x A S) ≤ v.sharesDown x A S) :
    w ≤ x := by
  have down := v.sharesDown_le x A S
  have up := v.le_sharesUp w (A + x) (S + v.sharesDown x A S)
  generalize v.sharesDown x A S = s at *
  have paid : w * (S + s + v.shares.toNat) ≤ s * (A + x + v.assets.toNat) :=
    Nat.le_trans up (Nat.mul_le_mul_right _ covered)
  have pos := v.sharesPos
  rcases Nat.lt_or_ge x w with more | le
  · exfalso
    have least : (x + 1) * (S + s + v.shares.toNat) ≤ w * (S + s + v.shares.toNat) :=
      Nat.mul_le_mul_right _ more
    have expand : (x + 1) * (S + s + v.shares.toNat)
        = x * (S + v.shares.toNat) + x * s + (S + s + v.shares.toNat) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm S s, Nat.mul_add]
    have value : s * (A + x + v.assets.toNat) = s * (A + v.assets.toNat) + x * s := by
      rw [Nat.add_right_comm A x, Nat.mul_add, Nat.mul_comm s x]
    omega
  · exact le

/-- The shares minted for `x` assets are worth, in the pool after that
deposit, `x` less at most one asset and the pool's assets before over the
virtual shares. -/
theorem deposit_loss (x A S : Nat) :
    x ≤ v.assetsDown (v.sharesDown x A S) (A + x) (S + v.sharesDown x A S)
      + (A + v.assets.toNat) / v.shares.toNat + 1 := by
  have lost := v.lt_sharesDown_succ x A S
  have back := v.lt_assetsDown_succ (v.sharesDown x A S) (A + x) (S + v.sharesDown x A S)
  generalize v.sharesDown x A S = s at *
  generalize v.assetsDown s (A + x) (S + s) = r at *
  have pos := v.sharesPos
  rcases Nat.lt_or_ge (r + (A + v.assets.toNat) / v.shares.toNat + 1) x with more | le
  · exfalso
    have whole : x * (S + s + v.shares.toNat) = x * (S + v.shares.toNat) + s * x := by
      rw [Nat.add_right_comm S s, Nat.mul_add, Nat.mul_comm x s]
    have value : s * (A + x + v.assets.toNat) = s * (A + v.assets.toNat) + s * x := by
      rw [Nat.add_right_comm A x, Nat.mul_add]
    have next : (s + 1) * (A + v.assets.toNat)
        = s * (A + v.assets.toNat) + (A + v.assets.toNat) := by
      rw [Nat.add_mul, Nat.one_mul]
    have short : x * (S + s + v.shares.toNat)
        < (r + 1) * (S + s + v.shares.toNat) + (A + v.assets.toNat) := by omega
    have split := Nat.div_add_mod (A + v.assets.toNat) v.shares.toNat
    have small := Nat.mod_lt (A + v.assets.toNat) pos
    generalize (A + v.assets.toNat) / v.shares.toNat = k at *
    have least : (r + 1 + (k + 1)) * (S + s + v.shares.toNat)
        ≤ x * (S + s + v.shares.toNat) := Nat.mul_le_mul_right _ (by omega)
    have parts : (r + 1 + (k + 1)) * (S + s + v.shares.toNat)
        = (r + 1) * (S + s + v.shares.toNat) + (k + 1) * (S + s + v.shares.toNat) :=
      Nat.add_mul _ _ _
    have floor : (k + 1) * v.shares.toNat ≤ (k + 1) * (S + s + v.shares.toNat) :=
      Nat.mul_le_mul_left _ (by omega)
    have units : (k + 1) * v.shares.toNat = v.shares.toNat * k + v.shares.toNat := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  · omega

end Virtual

/-! ## What the expressions compute -/

/-- A total with its virtual balance: the sum, or the overflow panic. -/
private theorem add_eval {e : Expr Ty.denote .u256} {c : Context} {x : U256} (k : U256)
    (he : e.eval c = .ok x) :
    (e + .const (toVal k)).eval c =
      if x.toNat + k.toNat < 2 ^ 256 then .ok (x + k) else .error (.panic 0x11) := by
  show (Expr.bin .add e (.const k)).eval c = _
  simp only [Expr.eval, he, BinOp.eval, Except.ok_bind, Except.pure_eq, Except.throw_eq]

/-- A sum of words that fits is the sum of the numbers. -/
private theorem toNat_add_fits (x k : U256) (fits : x.toNat + k.toNat < 2 ^ 256) :
    (x + k).toNat = x.toNat + k.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt fits]

/-- A sum of words with a positive addend that fits is not zero. -/
private theorem add_ne_zero (x k : U256) (pos : 0 < k.toNat)
    (fits : x.toNat + k.toNat < 2 ^ 256) : x + k ≠ 0 := by
  intro zero
  have sum := toNat_add_fits x k fits
  rw [zero] at sum
  have none : (0 : U256).toNat = 0 := rfl
  omega

variable (v : Virtual) {a A S : Expr Ty.denote .u256} {c : Context} {x t s r : U256}

/-- `toSharesDown` is `Virtual.sharesDown` of the values when both totals
with their virtual balances and the result fit a word, and the overflow
panic otherwise. -/
theorem toSharesDown_eval (ha : a.eval c = .ok x) (hA : A.eval c = .ok t)
    (hS : S.eval c = .ok s) :
    (toSharesDown v a A S).eval c =
      if s.toNat + v.shares.toNat < 2 ^ 256 ∧ t.toNat + v.assets.toNat < 2 ^ 256
          ∧ v.sharesDown x.toNat t.toNat s.toNat < 2 ^ 256 then
        .ok (BitVec.ofNat 256 (v.sharesDown x.toNat t.toNat s.toNat))
      else .error (.panic 0x11) := by
  have hb := add_eval v.shares hS
  have hd := add_eval v.assets hA
  by_cases fitS : s.toNat + v.shares.toNat < 2 ^ 256
  · by_cases fitA : t.toNat + v.assets.toNat < 2 ^ 256
    · rw [ite_eq_left fitS] at hb
      rw [ite_eq_left fitA] at hd
      rw [toSharesDown, Math.mulDiv_eval ha hb hd,
        ite_eq_right (add_ne_zero t v.assets v.assetsPos fitA), toNat_add_fits s _ fitS,
        toNat_add_fits t _ fitA]
      simp only [Virtual.sharesDown, fitS, fitA, true_and]
    · rw [ite_eq_left fitS] at hb
      rw [ite_eq_right fitA] at hd
      rw [toSharesDown, Math.mulDiv_error_divisor ha hb hd]
      simp only [fitA, false_and, and_false, ite_false]
  · rw [ite_eq_right fitS] at hb
    rw [toSharesDown, Math.mulDiv_error_right ha hb]
    simp only [fitS, false_and, ite_false]

/-- `toSharesUp` is `Virtual.sharesUp` of the values when both totals with
their virtual balances and the result fit a word, and the overflow panic
otherwise. -/
theorem toSharesUp_eval (ha : a.eval c = .ok x) (hA : A.eval c = .ok t)
    (hS : S.eval c = .ok s) :
    (toSharesUp v a A S).eval c =
      if s.toNat + v.shares.toNat < 2 ^ 256 ∧ t.toNat + v.assets.toNat < 2 ^ 256
          ∧ v.sharesUp x.toNat t.toNat s.toNat < 2 ^ 256 then
        .ok (BitVec.ofNat 256 (v.sharesUp x.toNat t.toNat s.toNat))
      else .error (.panic 0x11) := by
  have hb := add_eval v.shares hS
  have hd := add_eval v.assets hA
  by_cases fitS : s.toNat + v.shares.toNat < 2 ^ 256
  · by_cases fitA : t.toNat + v.assets.toNat < 2 ^ 256
    · rw [ite_eq_left fitS] at hb
      rw [ite_eq_left fitA] at hd
      rw [toSharesUp, Math.mulDivUp_eval ha hb hd,
        ite_eq_right (add_ne_zero t v.assets v.assetsPos fitA), toNat_add_fits s _ fitS,
        toNat_add_fits t _ fitA]
      simp only [Virtual.sharesUp, fitS, fitA, true_and]
    · rw [ite_eq_left fitS] at hb
      rw [ite_eq_right fitA] at hd
      rw [toSharesUp, Math.mulDivUp_error_divisor ha hb hd]
      simp only [fitA, false_and, and_false, ite_false]
  · rw [ite_eq_right fitS] at hb
    rw [toSharesUp, Math.mulDivUp_error_right ha hb]
    simp only [fitS, false_and, ite_false]

/-- `toAssetsDown` is `Virtual.assetsDown` of the values when both totals
with their virtual balances and the result fit a word, and the overflow
panic otherwise. -/
theorem toAssetsDown_eval (ha : a.eval c = .ok x) (hA : A.eval c = .ok t)
    (hS : S.eval c = .ok s) :
    (toAssetsDown v a A S).eval c =
      if t.toNat + v.assets.toNat < 2 ^ 256 ∧ s.toNat + v.shares.toNat < 2 ^ 256
          ∧ v.assetsDown x.toNat t.toNat s.toNat < 2 ^ 256 then
        .ok (BitVec.ofNat 256 (v.assetsDown x.toNat t.toNat s.toNat))
      else .error (.panic 0x11) := by
  have hb := add_eval v.assets hA
  have hd := add_eval v.shares hS
  by_cases fitA : t.toNat + v.assets.toNat < 2 ^ 256
  · by_cases fitS : s.toNat + v.shares.toNat < 2 ^ 256
    · rw [ite_eq_left fitA] at hb
      rw [ite_eq_left fitS] at hd
      rw [toAssetsDown, Math.mulDiv_eval ha hb hd,
        ite_eq_right (add_ne_zero s v.shares v.sharesPos fitS), toNat_add_fits s _ fitS,
        toNat_add_fits t _ fitA]
      simp only [Virtual.assetsDown, fitS, fitA, true_and]
    · rw [ite_eq_left fitA] at hb
      rw [ite_eq_right fitS] at hd
      rw [toAssetsDown, Math.mulDiv_error_divisor ha hb hd]
      simp only [fitS, false_and, and_false, ite_false]
  · rw [ite_eq_right fitA] at hb
    rw [toAssetsDown, Math.mulDiv_error_right ha hb]
    simp only [fitA, false_and, ite_false]

/-- The number a successful `toSharesDown` computed. -/
theorem toSharesDown_ok (ha : a.eval c = .ok x) (hA : A.eval c = .ok t) (hS : S.eval c = .ok s)
    (ok : (toSharesDown v a A S).eval c = .ok r) :
    r.toNat = v.sharesDown x.toNat t.toNat s.toNat := by
  rw [toSharesDown_eval v ha hA hS] at ok
  split at ok
  · rename_i fits
    cases ok
    exact Nat.mod_eq_of_lt fits.2.2
  · cases ok

/-- The number a successful `toSharesUp` computed. -/
theorem toSharesUp_ok (ha : a.eval c = .ok x) (hA : A.eval c = .ok t) (hS : S.eval c = .ok s)
    (ok : (toSharesUp v a A S).eval c = .ok r) :
    r.toNat = v.sharesUp x.toNat t.toNat s.toNat := by
  rw [toSharesUp_eval v ha hA hS] at ok
  split at ok
  · rename_i fits
    cases ok
    exact Nat.mod_eq_of_lt fits.2.2
  · cases ok

/-- The number a successful `toAssetsDown` computed. -/
theorem toAssetsDown_ok (ha : a.eval c = .ok x) (hA : A.eval c = .ok t) (hS : S.eval c = .ok s)
    (ok : (toAssetsDown v a A S).eval c = .ok r) :
    r.toNat = v.assetsDown x.toNat t.toNat s.toNat := by
  rw [toAssetsDown_eval v ha hA hS] at ok
  split at ok
  · rename_i fits
    cases ok
    exact Nat.mod_eq_of_lt fits.2.2
  · cases ok

/-- Exact-share minting charges the ceiling, with the same overflow checks
as the inverse operation. -/
theorem toAssetsUp_eval (ha : a.eval c = .ok x) (hA : A.eval c = .ok t)
    (hS : S.eval c = .ok s) :
    (toAssetsUp v a A S).eval c =
      if t.toNat + v.assets.toNat < 2 ^ 256 ∧ s.toNat + v.shares.toNat < 2 ^ 256
          ∧ v.assetsUp x.toNat t.toNat s.toNat < 2 ^ 256 then
        .ok (BitVec.ofNat 256 (v.assetsUp x.toNat t.toNat s.toNat))
      else .error (.panic 0x11) :=
  toSharesUp_eval v.inverse ha hS hA

theorem toAssetsUp_ok (ha : a.eval c = .ok x) (hA : A.eval c = .ok t) (hS : S.eval c = .ok s)
    (ok : (toAssetsUp v a A S).eval c = .ok r) :
    r.toNat = v.assetsUp x.toNat t.toNat s.toNat :=
  toSharesUp_ok v.inverse ha hS hA ok

end Omegyu.Std.Shares
