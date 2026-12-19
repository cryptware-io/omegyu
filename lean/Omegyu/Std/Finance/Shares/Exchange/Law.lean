import Omegyu.Std.Finance.Shares.Exchange
import Omegyu.Std.Finance.Shares.Law
import Omegyu.Logic.Simp

/-! # Exact-input and exact-output share prices

Mutations with a passing control on 2026-12-14. Inverting the input
check broke `inconsistent`. Reversing any one of the four roundings,
allowing one zero leg or swapping the result fields broke `fill_ok`. Swapping the virtual assets for virtual shares broke
`exchange_ok`. Using the live shares as the debt or the wrong initial
share count broke `debt_ok`. The rounding inequalities, `no_gain` and
full debt repayment use these two cases.
-/

namespace Omegyu.Std.Shares

/-- The request fixes exactly one positive leg. The other is the nearest
integer in the direction which favors the pool. -/
structure Quoted (v : Virtual) (flow : Flow) (a b A S x y : U256) : Prop where
  assets : 0 < x
  shares : 0 < y
  price :
    (a = x ∧ b = 0 ∧ y.toNat = (match flow with
      | .pay => v.sharesDown
      | .receive => v.sharesUp) x.toNat A.toNat S.toNat) ∨
    (b = y ∧ a = 0 ∧ x.toNat = (match flow with
      | .pay => v.assetsUp
      | .receive => v.assetsDown) y.toNat A.toNat S.toNat)

variable {v : Virtual} {flow : Flow} {a b A S x y : U256}

theorem Quoted.pay (q : Quoted v .pay a b A S x y) :
    y.toNat ≤ v.sharesDown x.toNat A.toNat S.toNat := by
  rcases q.price with ⟨_, _, price⟩ | ⟨_, _, price⟩
  · exact Nat.le_of_eq price
  · exact (v.assetsUp_le_iff _ _ _ _).mp (Nat.le_of_eq price.symm)

theorem Quoted.receive (q : Quoted v .receive a b A S x y) :
    x.toNat ≤ v.assetsDown y.toNat A.toNat S.toNat := by
  rcases q.price with ⟨_, _, price⟩ | ⟨_, _, price⟩
  · exact (v.inverse.assetsUp_le_iff _ _ _ _).mp (Nat.le_of_eq price.symm)
  · exact Nat.le_of_eq price

/-- Paying assets and receiving them back at the same price cannot
extract a profit, whichever leg the caller fixes. -/
theorem no_gain {a' b' z : U256} (paid : Quoted v .pay a b A S x y)
    (received : Quoted v .receive a' b' A S z y) : z ≤ x := by
  have cost := (v.assetsUp_le_iff _ _ _ _).mpr paid.pay
  apply BitVec.le_def.mpr
  refine Nat.le_trans received.receive (Nat.le_trans ?_ cost)
  exact Nat.div_le_div_right (Nat.le_add_right _ _)

variable {ι : Operand} {c : Context} {s post : State} {ρ : Ty}
  {k : Amounts.Expr Ty.denote → Stmt Ty.denote ι ρ} {r : ρ.denote}

theorem inconsistent (flow : Flow) (A S : U256)
    (invalid : a = 0 ↔ b = 0) (c : Context) (s : State) (ρ : Ty)
    (k : Amounts.Expr Ty.denote → Stmt Ty.denote ι ρ) :
    (fill flow (.var a) (.var b) (.var A) (.var S) ρ k).run c s =
      .error (.error Error.InconsistentInput.decl []) := by
  change a = 0#256 ↔ b = 0#256 at invalid
  simp only [fill, evm_simp]
  simp [invalid]

/-- The exchange at an exact asset and share ratio. -/
structure Filled (flow : Flow) (a b A S x y : U256) : Prop where
  assets : 0 < x
  shares : 0 < y
  price :
    (a = x ∧ b = 0 ∧ y.toNat = (match flow with
      | .pay => x.toNat * S.toNat / A.toNat
      | .receive => (x.toNat * S.toNat + (A.toNat - 1)) / A.toNat)) ∨
    (b = y ∧ a = 0 ∧ x.toNat = (match flow with
      | .pay => (y.toNat * A.toNat + (S.toNat - 1)) / S.toNat
      | .receive => y.toNat * A.toNat / S.toNat))

private theorem ceil_ge (n d : Nat) (pos : 0 < d) :
    n ≤ (n + (d - 1)) / d * d := by
  have sum := Nat.div_add_mod (n + (d - 1)) d
  have small := Nat.mod_lt (n + (d - 1)) pos
  rw [Nat.mul_comm d] at sum
  omega

theorem Filled.repay (q : Filled .pay a b A S x y) (live : 0 < S.toNat) :
    y.toNat * A.toNat ≤ x.toNat * S.toNat := by
  rcases q.price with ⟨_, _, price⟩ | ⟨_, _, price⟩
  · rw [price]
    exact Nat.div_mul_le_self _ _
  · rw [price]
    exact ceil_ge _ _ live

theorem Filled.borrow (q : Filled .receive a b A S x y) (live : 0 < A.toNat) :
    x.toNat * S.toNat ≤ y.toNat * A.toNat := by
  rcases q.price with ⟨_, _, price⟩ | ⟨_, _, price⟩
  · rw [price]
    exact ceil_ge _ _ live
  · rw [price]
    exact Nat.div_mul_le_self _ _

/-- Retiring every share covers all debt. Specifying the shares
directly collects exactly that debt, including the last unit. -/
theorem Filled.full (q : Filled .pay a b A S x S) (live : 0 < S.toNat) :
    A ≤ x ∧ (a = 0 → x = A) := by
  constructor
  · apply BitVec.le_def.mpr
    apply Nat.le_of_mul_le_mul_right _ live
    rw [Nat.mul_comm A.toNat]
    exact q.repay live
  · intro zero
    rcases q.price with ⟨rfl, _, _⟩ | ⟨_, _, price⟩
    · have h := q.assets; bv_omega
    · apply BitVec.eq_of_toNat_eq
      change x.toNat = (S.toNat * A.toNat + (S.toNat - 1)) / S.toNat at price
      rw [price, Nat.mul_add_div live, Nat.div_eq_of_lt (show S.toNat - 1 < S.toNat by omega),
        Nat.add_zero]

theorem fill_ok
    (ok : (fill flow (.var a) (.var b) (.var A) (.var S) ρ k).run c s = .ok (r, post)) :
    ∃ x y, Filled flow a b A S x y ∧ (k (.var (x, y, ()))).run c s = .ok (r, post) := by
  simp only [fill, bind, pure] at ok
  simp only [Amounts.Expr.mk, Amounts.Expr.assets, Amounts.Expr.shares,
    branch, evm_simp] at ok
  simp at ok
  obtain ⟨one, ok⟩ := ok
  by_cases zero : a = 0#256
  · subst a
    simp only [evm_simp, Values.get] at ok
    simp at ok
    obtain ⟨x, _, _, _, ⟨_, computed, ⟨rfl, rfl⟩, rfl⟩, ⟨hx, hy⟩, run⟩ := ok
    refine ⟨_, _, ⟨hx, hy, .inr ⟨rfl, rfl, ?_⟩⟩, run⟩
    cases flow
    · exact (Math.mulDivUp_ok rfl rfl rfl computed).2
    · exact (Math.mulDiv_ok rfl rfl rfl computed).2
  · have empty : b = 0 := Classical.byContradiction fun h => one (iff_of_false zero h)
    subst b
    simp only [evm_simp, Values.get] at ok
    simp [zero] at ok
    obtain ⟨_, y, _, _, ⟨_, computed, ⟨rfl, rfl⟩, rfl⟩, ⟨hx, hy⟩, run⟩ := ok
    refine ⟨_, _, ⟨hx, hy, .inl ⟨rfl, rfl, ?_⟩⟩, run⟩
    cases flow
    · exact (Math.mulDiv_ok rfl rfl rfl computed).2
    · exact (Math.mulDivUp_ok rfl rfl rfl computed).2

theorem exchange_ok
    (ok : (exchange v flow (.var a) (.var b) (.var A) (.var S) ρ k).run c s = .ok (r, post)) :
    ∃ x y, Quoted v flow a b A S x y ∧ (k (.var (x, y, ()))).run c s = .ok (r, post) := by
  simp only [exchange, bind] at ok
  simp only [evm_simp] at ok
  simp at ok
  obtain ⟨_, ⟨ha, rfl⟩, _, ⟨hs, rfl⟩, ran⟩ := ok
  obtain ⟨x, y, q, run⟩ := fill_ok ran
  refine ⟨x, y, ⟨q.assets, q.shares, ?_⟩, run⟩
  have price := q.price
  erw [BitVec.toNat_add, Nat.mod_eq_of_lt hs, BitVec.toNat_add, Nat.mod_eq_of_lt ha] at price
  cases flow <;> exact price

theorem debt_ok
    (ok : (debt v flow (.var a) (.var b) (.var A) (.var S) ρ k).run c s = .ok (r, post)) :
    (A = 0 ↔ S = 0) ∧ ∃ x y, Filled flow a b (if S = 0 then v.assets else A)
      (if S = 0 then v.shares else S) x y ∧ (k (.var (x, y, ()))).run c s = .ok (r, post) := by
  simp only [debt, bind] at ok
  simp only [evm_simp] at ok
  simp at ok
  refine ⟨ok.1.symm, ?_⟩
  by_cases h : S = 0
  · rw [ite_eq_left h, ite_eq_left h]
    subst S
    simp at ok
    exact fill_ok ok.2
  · rw [ite_eq_right h, ite_eq_right h]
    change S ≠ 0#256 at h
    simp [h] at ok
    exact fill_ok ok.2

end Omegyu.Std.Shares
