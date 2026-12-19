import Omegyu.Std.Finance.AMM.Stable.Theory
import Omegyu.Std.Math.Law
import Omegyu.Logic.Simp

/-! # Verification of a StableSwap quote against the live reserves

`verify_ok` connects successful on-chain checks to `Priced`. The
independent inequalities imply maximal output, unique certificates
and preservation at every rational depth via `Priced.maximal`,
`Priced.unique` and `Priced.preserves_depth`.

With a passing control on 2026-12-14, using 3xy, subtracting two
instead of one from the amplification coefficient or accepting a
margin only at equality broke `compare_ok`. Changing 4A to 3A,
using the other token's scale, checking d or d−2 in place of d−1,
or checking either output boundary twice broke `verify_ok`. A fee
mutation reached the recursion limit and is excluded. Returning the
lower bracket broke `bracket` and returning the entire reserve failed
the solver's proof of the output amount. See also `Math.mulLe_eval`.
-/

namespace Omegyu.Std.AMM.Stable

variable {ι : Operand} {c : Context} {s post : State} {ρ : Ty} {z : ρ.denote}
  {amp sx sy input n x y d out : U256}

private theorem mul {a b p : U256} (fit : a.toNat * b.toNat < 2 ^ 256) (eq : a * b = p) :
    p.toNat = a.toNat * b.toNat := by rw [← eq, BitVec.toNat_mul, Nat.mod_eq_of_lt fit]

private theorem add {a b p : U256} (fit : a.toNat + b.toNat < 2 ^ 256) (eq : a + b = p) :
    p.toNat = a.toNat + b.toNat := by rw [← eq, BitVec.toNat_add, Nat.mod_eq_of_lt fit]

private theorem sub {a b p : U256} (fit : b.toNat ≤ a.toNat) (eq : a - b = p) :
    p.toNat = a.toNat - b.toNat := by rw [← eq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr fit)]

theorem compare_ok {upper : Bool} {k : Expr Ty.denote .bool → Stmt Ty.denote ι ρ}
    (ok : (compareAt upper (.var n) (.var x) (.var y) (.var d) ρ k).run c s =
      .ok (z, post)) :
    ∃ b : Bool, (b = true ↔ if upper then capacity n.toNat x.toNat y.toNat d.toNat ≤ cube d.toNat
      else Supports n.toNat x.toNat y.toNat d.toNat) ∧
      (k (.var b)).run c s = .ok (z, post) := by
  simp only [compareAt, bind] at ok
  simp only [evm_simp] at ok
  simp [-Bool.exists_bool] at ok
  obtain ⟨xy, ⟨fxy, exy⟩, area, ⟨fa, ea⟩, sum, ⟨fs, es⟩, high, ⟨fh, eh⟩,
    pred, ⟨fp, ep⟩, low, ⟨fl, el⟩, margin, choice, square, ⟨fq, eq⟩, b, result, run⟩ := ok
  have A : area.toNat = x.toNat * y.toNat * 4 := by
    rw [mul fa ea, mul fxy exy]
    rfl
  have H := mul fh eh
  have L := mul fl el
  rw [add fs es] at H
  rw [sub (b := 1#256) fp ep] at L
  have M : margin.toNat = (x.toNat + y.toNat) * n.toNat - (n.toNat - 1) * d.toNat := by
    rcases choice with ⟨_, fit, rfl⟩ | ⟨gt, rfl⟩
    · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr fit), H, L]
      rfl
    · have less := BitVec.lt_def.mp gt
      rw [H, L] at less
      exact (Nat.sub_eq_zero_of_le (Nat.le_of_lt less)).symm
  refine ⟨b, ?_, run⟩
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at result ⊢
  all_goals
    erw [Math.mulLe_eval rfl rfl rfl rfl] at result
    rw [← Except.ok.inj result, decide_eq_true_eq, A, M, mul fq eq]
    rfl

theorem verify_ok {k : Unit → Stmt Ty.denote ι ρ} (scale : 0 < sy)
    (ok : (verify (.var amp) (.var sx) (.var sy) (.var input) (.var x) (.var y)
      (.var d) (.var out) ρ k).run c s = .ok (z, post)) :
    Priced amp.toNat sx.toNat sy.toNat input.toNat x.toNat y.toNat d.toNat out.toNat ∧
    (k ()).run c s = .ok (z, post) := by
  simp only [verify, bind] at ok
  simp only [evm_simp] at ok
  simp at ok
  obtain ⟨n, ⟨fnn, en⟩, u, ⟨fu, eu⟩, v, ⟨fv, ev⟩, previous, ⟨fd, ed⟩, checks⟩ := ok
  obtain ⟨b, upper, more⟩ := compare_ok checks
  simp [evm_simp] at more
  obtain ⟨rfl, next⟩ := more
  obtain ⟨b, lower, more⟩ := compare_ok next
  simp [evm_simp] at more
  obtain ⟨rfl, added, ⟨fi, ei⟩, fee, amount, nextX, ⟨fx, ex⟩,
    rest, ⟨fr, er⟩, left, ⟨fl, el⟩, less, ⟨fs, es⟩, bounds⟩ := more
  obtain ⟨b, fair, last⟩ := compare_ok bounds
  simp [evm_simp] at last
  obtain ⟨rfl, final⟩ := last
  obtain ⟨b, tight, tail⟩ := compare_ok final
  simp [evm_simp] at tail
  obtain ⟨rfl, run⟩ := tail
  have N : n.toNat = amp.toNat * 4 := mul fnn en
  have D : previous.toNat = d.toNat - 1 := sub (b := 1#256) fd ed
  have X : nextX.toNat = x.toNat * sx.toNat + net (input.toNat * sx.toNat) := by
    rw [add fx ex, mul fu eu, (Math.mulDiv_ok rfl rfl rfl amount).2, mul fi ei]
    rfl
  have Y : left.toNat = (y.toNat - out.toNat) * sy.toNat := by rw [mul fl el, sub fr er]
  have Z : less.toNat = (y.toNat - (out.toNat + 1)) * sy.toNat := by
    rw [sub fs es, Y, ← Nat.sub_sub, Nat.sub_mul _ 1, Nat.one_mul]
  have live : out.toNat < y.toNat := by
    rw [Y] at fs
    have pos : 0 < sy.toNat := BitVec.lt_def.mp scale
    apply Nat.lt_of_not_ge
    intro h
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul] at fs
    omega
  simp [N, D, mul fu eu, mul fv ev, X, Y, Z] at upper lower fair tight
  exact ⟨⟨fd, upper, lower, live, fair, tight⟩, run⟩

end Omegyu.Std.AMM.Stable
