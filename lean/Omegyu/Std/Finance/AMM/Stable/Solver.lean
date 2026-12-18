import Omegyu.Std.Finance.AMM.Stable.Theory

/-! # Off-chain solver for a two-word StableSwap certificate -/

namespace Omegyu.Std.AMM.Stable

/-- A solver may return a candidate only with proof of its price. -/
structure Quote (amp sx sy input x y : Nat) where
  depth : U256
  output : U256
  positive : 0 < output
  priced : Priced amp sx sy input x y depth.toNat output.toNat

private def boundary (p : Nat → Bool) (lo hi : Nat) : Nat :=
  if stop : hi ≤ lo + 1 then hi
  else
    let mid := (hi + lo) / 2
    if p mid then boundary p lo mid else boundary p mid hi
termination_by hi - lo
decreasing_by all_goals omega

private theorem bracket (p : Nat → Bool) (lo hi : Nat)
    (start : p lo = false) (finish : p hi = true) (ordered : lo < hi) :
    lo < boundary p lo hi ∧ boundary p lo hi ≤ hi ∧
      p (boundary p lo hi) = true ∧ p (boundary p lo hi - 1) = false := by
  unfold boundary
  split
  · exact ⟨ordered, Nat.le_refl _, finish, by rw [show hi - 1 = lo by omega, start]⟩
  · dsimp only
    split
    · rename_i h
      obtain ⟨low, high, yes, no⟩ := bracket p lo _ start h (by omega)
      exact ⟨low, by omega, yes, no⟩
    · rename_i h
      obtain ⟨low, high, yes, no⟩ := bracket p ((hi + lo) / 2) hi (by simpa using h) finish (by omega)
      exact ⟨by omega, high, yes, no⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- Inputs and reserves are in token base units. A failed bracket
means no positive certified output. The second search works directly
in output base units, including when the two scales differ. -/
def solve (amp sx sy input x y : Nat) : Option (Quote amp sx sy input x y) := do
  let n := amp * 4
  let u := x * sx
  let v := y * sy
  let above := fun d => decide (capacity n u v d ≤ cube d)
  if root : above 0 = false ∧ above (u + v) = true ∧ 0 < u + v then
    let d := boundary above 0 (u + v)
    have h := bracket above 0 (u + v) root.1 root.2.1 root.2.2
    let next := u + net (input * sx)
    let enough := fun r => decide (cube d ≤ capacity n next (r * sy) d)
    if feasible : enough 0 = false ∧ enough y = true ∧ 0 < y then
      let r := boundary enough 0 y
      have result := bracket enough 0 y feasible.1 feasible.2.1 feasible.2.2
      if fits : d < 2 ^ 256 ∧ y - r < 2 ^ 256 ∧ r < y then
        let depth := BitVec.ofNat 256 d
        let output := BitVec.ofNat 256 (y - r)
        have hd : depth.toNat = d := Nat.mod_eq_of_lt fits.1
        have ho : output.toNat = y - r := Nat.mod_eq_of_lt fits.2.1
        have pos : 0 < output := BitVec.lt_def.mpr (by rw [ho]; exact Nat.sub_pos_of_lt fits.2.2)
        return ⟨depth, output, pos, by
          rw [hd, ho]
          have hr : 0 < r := result.1
          have le : r ≤ y := result.2.1
          refine ⟨h.1, of_decide_eq_true h.2.2.1, Nat.lt_of_not_ge (of_decide_eq_false h.2.2.2),
            by omega, ?_, ?_⟩
          · rw [Nat.sub_sub_self le]
            unfold Supports
            exact of_decide_eq_true result.2.2.1
          · rw [← Nat.sub_sub, Nat.sub_sub_self le]
            unfold Supports
            exact of_decide_eq_false result.2.2.2⟩
      else none
    else none
  else none

end Omegyu.Std.AMM.Stable
