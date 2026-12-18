import Omegyu.Std.Storage.Packing.Layout

/-!
# Ordinary layouts accept every value

The standard layout uses the declared width of each scalar. The checked
narrowing of a recursive edge is a separate choice in the node format.
-/

namespace Omegyu.Std.Packing

private theorem repeated {τ : Ty} {f : Format τ} (h : f.check.unconditional = true)
    (n : Nat) : (Vector.fields f n).unconditional = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact Bool.and_eq_true_iff.mpr ⟨h, ih⟩

mutual
theorem layout_unconditional : (t : Ty) → (layout t).check.unconditional = true
  | .uint _ | .int _ | .address | .bool | .fixed _ | .wide _ | .string | .bytes | .array _ => rfl
  | .tuple ts ns => by
    simp only [layout, Fields.tuple, layouts_unconditional ts, ↓reduceDIte]
    rfl
  | .sum ts ns l => by
    rw [layout, Fields.sum]
    by_cases h : ts ≠ []
    · rw [dite_eq_left h]
      by_cases size : tagWidth ts.length < 257
      · rw [dite_eq_left size]
        simp only [Fields.choice, layouts_unconditional ts, ↓reduceDIte]
        rfl
      · rw [dite_eq_right size]
        rfl
    · rw [dite_eq_right h]
      rfl
  | .vector t n pos => by
    rw [layout]
    by_cases size : n ≤ 2 ^ 256
    · rw [dite_eq_left size]
      simp only [Format.vector, repeated (layout_unconditional t) n, ↓reduceDIte]
      rfl
    · rw [dite_eq_right size]
      rfl

theorem layouts_unconditional : (ts : List Ty) → (layouts ts).unconditional = true
  | [] => rfl
  | t :: ts => Bool.and_eq_true_iff.mpr ⟨layout_unconditional t, layouts_unconditional ts⟩
end

theorem layout_total (t : Ty) : ∀ x, (layout t).Fits x :=
  Check.holds (layout_unconditional t)

end Omegyu.Std.Packing
