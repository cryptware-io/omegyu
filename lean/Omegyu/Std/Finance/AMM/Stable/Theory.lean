import Omegyu.Std.Finance.AMM.Stable

/-! # Amplified invariant and maximal output in token base units -/

namespace Omegyu.Std.AMM.Stable

def cube (d : Nat) := d * d * d

def capacity (n x y d : Nat) :=
  x * y * 4 * ((x + y) * n - (n - 1) * d)

def Supports (n x y d : Nat) := cube d ≤ capacity n x y d

/-- Usual two-asset StableSwap inequality, with n = 4A. -/
theorem cubic {n x y d : Nat} (positive : 0 < d) :
    Supports n x y d ↔
      d * d * d + x * y * 4 * ((n - 1) * d) ≤ x * y * 4 * ((x + y) * n) := by
  unfold Supports cube capacity
  rw [Nat.mul_sub]
  have pos := Nat.mul_pos (Nat.mul_pos positive positive) positive
  omega

theorem balanced (n x : Nat) (h : 0 < n) : capacity n x x (x + x) = cube (x + x) := by
  unfold capacity cube
  have e : (x + x) * n - (n - 1) * (x + x) = x + x := by
    rw [Nat.mul_comm (n - 1), ← Nat.mul_sub, show n - (n - 1) = 1 by omega, Nat.mul_one]
  rw [e]
  congr 1
  rw [Nat.add_mul, Nat.mul_add]
  omega

theorem symmetric (n x y d : Nat) : Supports n x y d ↔ Supports n y x d := by
  unfold Supports capacity
  rw [Nat.mul_comm x y, Nat.add_comm x y]

variable {n x y d e z u v : Nat}

theorem deeper (h : d < e) : cube d < cube e :=
  Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h h) h

theorem smaller (h : d ≤ e) : capacity n x y e ≤ capacity n x y d :=
  Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h) _)

theorem larger (hx : x ≤ u) (hy : y ≤ v) : capacity n x y d ≤ capacity n u v d :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy))
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add hx hy)) _)

theorem Supports.reserves (h : Supports n x y d) (hx : x ≤ u) (hy : y ≤ v) :
    Supports n u v d :=
  Nat.le_trans h (larger hx hy)

theorem Supports.lower (h : Supports n x y e) (le : d ≤ e) : Supports n x y d :=
  Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul le le) le) (Nat.le_trans h (smaller le))

theorem Supports.bound (h : Supports n x y e) (upper : capacity n x y d ≤ cube d) : e ≤ d := by
  apply Nat.le_of_not_gt
  intro lt
  exact Nat.not_lt_of_ge (Nat.le_trans h (Nat.le_trans (smaller (Nat.le_of_lt lt)) upper))
    (deeper lt)

private theorem scaleCapacity (k : Nat) :
    capacity n (x * k) (y * k) (d * k) = capacity n x y d * cube k := by
  unfold capacity cube
  rw [← Nat.add_mul, Nat.mul_right_comm (x + y) k n, ← Nat.mul_assoc (n - 1), ← Nat.sub_mul]
  ac_rfl

theorem scales (k : Nat) (positive : 0 < k) :
    Supports n (x * k) (y * k) (d * k) ↔ Supports n x y d := by
  unfold Supports
  rw [scaleCapacity, show cube (d * k) = cube d * cube k by unfold cube; ac_rfl]
  exact Nat.mul_le_mul_right_iff (Nat.mul_pos (Nat.mul_pos positive positive) positive)

/-- Every rational depth admitted before remains affordable afterwards.
The denominator is arbitrary, so this compares the curves even between
two integer ticks. -/
def Preserved (n x y u v : Nat) : Prop :=
  ∀ k, 0 < k → ∀ z, Supports n (x * k) (y * k) z → Supports n (u * k) (v * k) z

theorem preserves (upper : capacity n x y d ≤ cube d) (after : Supports n u v d) :
    Preserved n x y u v := by
  intro k positive z before
  have bound : capacity n (x * k) (y * k) (d * k) ≤ cube (d * k) := by
    rw [scaleCapacity, show cube (d * k) = cube d * cube k by unfold cube; ac_rfl]
    exact Nat.mul_le_mul_right _ upper
  exact ((scales k positive).mpr after).lower (before.bound bound)

def net (input : Nat) := input * 9996 / 10000

structure Priced (amp sx sy input x y d out : Nat) : Prop where
  depth : 0 < d
  upper : capacity (amp * 4) (x * sx) (y * sy) d ≤ cube d
  lower : cube (d - 1) < capacity (amp * 4) (x * sx) (y * sy) (d - 1)
  remains : out < y
  fair : Supports (amp * 4) (x * sx + net (input * sx)) ((y - out) * sy) d
  tight : ¬Supports (amp * 4) (x * sx + net (input * sx)) ((y - (out + 1)) * sy) d

variable {amp sx sy input out other : Nat}

theorem Priced.preserves_depth (q : Priced amp sx sy input x y d out) :
    Preserved (amp * 4) (x * sx) (y * sy) ((x + input) * sx) ((y - out) * sy) := by
  apply preserves q.upper
  apply q.fair.reserves _ (Nat.le_refl _)
  rw [Nat.add_mul, net]
  omega

theorem Priced.maximal (q : Priced amp sx sy input x y d out)
    (ok : Supports (amp * 4) (x * sx + net (input * sx)) ((y - other) * sy) d) :
    other ≤ out := by
  apply Nat.le_of_not_gt
  intro gt
  exact q.tight (ok.reserves (Nat.le_refl _) (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left gt _)))

theorem Priced.unique (q : Priced amp sx sy input x y d out)
    (r : Priced amp sx sy input x y e other) : d = e ∧ out = other := by
  have depth {n u v i j : Nat} (h : capacity n u v i ≤ cube i)
      (l : cube (j - 1) < capacity n u v (j - 1)) : j ≤ i := by
    apply Nat.le_of_not_gt
    intro lt
    have le : i ≤ j - 1 := by omega
    exact Nat.not_lt_of_ge (Nat.le_trans (smaller le)
      (Nat.le_trans h (Nat.mul_le_mul (Nat.mul_le_mul le le) le))) l
  have eq := Nat.le_antisymm (depth r.upper q.lower) (depth q.upper r.lower)
  subst e
  exact ⟨rfl, Nat.le_antisymm (r.maximal q.fair) (q.maximal r.fair)⟩

end Omegyu.Std.AMM.Stable
