import Omegyu.Dsl.Box
import Omegyu.Logic.Simp
import Omegyu.Logic.Effect

/-!
# A finite group of recursive positions

Every child selected by a checked interval is in the prefix. Relative
indices do not overflow. A read-only fold uses exactly those children
in order, with no traversal when the group is empty.
-/

namespace Omegyu.Box.Children

variable {ι : Operand} {X : Type} {c : Context} {st : State} {ρ σ : Ty} {lo hi limit j : U256}
    {get : Expr Ty.denote .u256 → Code Ty.denote ι X}

def block (lo hi : U256) (get : Expr Ty.denote .u256 → Code Ty.denote ι X) :
    Children Ty.denote ι X :=
  ⟨.var lo, .var (hi - lo), get⟩

theorem checked_run {bound : Expr Ty.denote .u256} {span : Expr Ty.denote Span}
    (parent : bound.eval c = .ok limit) (edges : span.eval c = .ok (lo, hi, ()))
    (k : Children Ty.denote ι X → Stmt Ty.denote ι ρ) :
    (checked bound span get ρ k).run c st =
      if lo ≤ hi ∧ hi ≤ limit then (k (block lo hi get)).run c st
      else .error (.panic invalidTag) := by
  simp only [checked, evm_simp, parent, edges, Values.get, decide_eq_true_eq]
  by_cases order : lo ≤ hi
  · have ok := BitVec.le_def.mp order
    simp [block, order, ok, Except.ok_bind]
  · simp [order]

theorem inside (order : lo ≤ hi) (prior : hi ≤ limit) (below : j.toNat < hi.toNat - lo.toNat) :
    (lo + j).toNat = lo.toNat + j.toNat ∧ lo + j < limit := by
  have h := BitVec.le_def.mp order
  have lim := BitVec.le_def.mp prior
  have size := limit.isLt
  rw [BitVec.lt_def, BitVec.toNat_add_of_lt (show lo.toNat + j.toNat < 2 ^ 256 by omega)]
  exact ⟨rfl, by omega⟩

theorem at_run {index : Expr Ty.denote .u256} (order : lo ≤ hi) (idx : index.eval c = .ok j)
    (k : X → Stmt Ty.denote ι ρ) :
    ((block lo hi get).at index ρ k).run c st =
      if j.toNat < hi.toNat - lo.toNat then (get (.var (lo + j)) ρ k).run c st
      else .error (.panic 0x32) := by
  simp only [Children.at, block, evm_simp, idx, decide_eq_true_eq, BitVec.lt_def,
    BitVec.toNat_sub_of_le order]
  split
  · next h =>
    have := hi.isLt
    simp [show lo.toNat + j.toNat < 2 ^ 256 by omega, Except.ok_bind]
  · rfl

theorem fold_run (order : lo ≤ hi) {init : Expr Ty.denote σ} {v : σ.denote}
    (start : init.eval c = .ok v)
    {body : X → Expr Ty.denote σ → Code Ty.denote ι (Expr Ty.denote σ)}
    (f : σ.denote → Nat → σ.denote)
    (step : ∀ i acc, i < hi.toNat - lo.toNat →
      ((do body (← get (.var (lo + BitVec.ofNat 256 i))) (.var acc)) :
        Code Ty.denote ι (Expr Ty.denote σ)).toStmt.run c st = .ok (f acc (lo.toNat + i), st))
    (k : Expr Ty.denote σ → Stmt Ty.denote ι ρ) :
    ((block lo hi get).fold init body ρ k).run c st =
      (k (.var ((List.range (hi.toNat - lo.toNat)).foldl
        (fun acc i => f acc (lo.toNat + i)) v))).run c st := by
  simp only [fold, block, evm_simp, start, BitVec.toNat_sub_of_le order]
  rw [iterate_fold (g := fun acc i => f acc (lo.toNat + i))
    (stop := hi.toNat - lo.toNat) _ _ 0 v (by omega)]
  · simp only [Except.ok_bind, List.range_eq_range']
  · intro i acc small
    have := hi.isLt
    simp only [evm_simp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 256 by omega),
      show lo.toNat + i < 2 ^ 256 by omega, ite_true]
    exact step i acc small

end Omegyu.Box.Children
