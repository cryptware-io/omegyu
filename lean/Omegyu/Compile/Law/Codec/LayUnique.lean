import Omegyu.Compile.Law.Codec.LayAbi
import Omegyu.Compile.Law.Codec.LayReadAt
import Omegyu.Compile.Law.Codec.Component

/-!
# The data holds one value at a place

`lay_unique`: two values of a type the codec takes laid out at the same
place (`Lay`) are equal, when `stop < 2 ^ 64` and `limit < 2 ^ 256`.  A
static value is its words (`Ty.encode_injective`); a dynamic one is read
back from its encoding (`lay_iff`, `readAt_dynamic`).

The bound on `limit` matters for arrays of empty tuples. Counts zero
and `2 ^ 256` encode the same word, with no payload in either case.

Mutations checked on copies:

| Change | Rejected at |
|---|---|
| Allow a limit of `2 ^ 256` | `lay_unique` at `readAt_dynamic` |
| Use `2 ^ 256 - 1` empty tuples for the collision | `layUnique_limit` at `wrap` |
-/

namespace Omegyu.Compile.Codec

/-- Two values laid out at the same place are equal. -/
theorem lay_unique (τ : Ty) (small : τ.small = true) (W : Nat → U256) (stop limit b h t : Nat)
    (x y : τ.denote) (below : stop < 2 ^ 64) (few : limit < 2 ^ 256)
    (lx : Lay W stop limit b τ x h t) (ly : Lay W stop limit b τ y h t) : x = y := by
  cases d : τ.dynamic
  · rw [lay_static d] at lx ly
    exact Ty.encode_injective τ (Ty.fits_of_static τ x d) (Ty.fits_of_static τ y d)
      (lx.symm.trans ly)
  · obtain ⟨_, wx, ex, cx⟩ := (lay_iff W stop limit τ small d x b h t).mp lx
    obtain ⟨_, wy, ey, cy⟩ := (lay_iff W stop limit τ small d y b h t).mp ly
    let f : Nat → U256 := fun i => if i = 0 then 0 else W (b + t + 32 * (i - 1))
    have holds (z : τ.denote) (w : wordsFrom W (b + t) (τ.abi z).length = τ.abi z) :
        Ty.Holds f 1 (τ.abi z) := by
      intro k hk
      rw [List.getElem_of_eq w.symm hk]
      simp [f, wordsFrom]
    have loc : 1 + (f 0).toNat / 32 = 1 := by simp [f]
    have rx := readAt_dynamic τ x d
      (limit := max limit ((τ.abi x).length + (τ.abi y).length)) (by omega)
      (Capped.mono (by omega) τ x cx) (by omega) (by omega) (holds x wx) loc
    have ry := readAt_dynamic τ y d
      (limit := max limit ((τ.abi x).length + (τ.abi y).length)) (by omega)
      (Capped.mono (by omega) τ y cy) (by omega) (by omega) (holds y wy) loc
    exact rx.symm.trans ry

/-- Uniqueness fails without a bound on `limit`: none and `2 ^ 256` empty
tuples are laid out alike as an array, their count word `0` either way. -/
theorem layUnique_limit : ¬ (∀ (x y : List Unit),
    Lay (fun _ => 0) 64 (2 ^ 256) 0 (.array (.tuple [])) x 0 0 →
    Lay (fun _ => 0) 64 (2 ^ 256) 0 (.array (.tuple [])) y 0 0 → x = y) := by
  intro unique
  obtain ⟨ys, count⟩ : ∃ ys : List Unit, ys.length = 2 ^ 256 :=
    ⟨List.replicate (2 ^ 256) (), List.length_replicate⟩
  have dyn : (Ty.tuple []).dynamic = false := rfl
  have size : (Ty.tuple []).size = 0 := rfl
  have nil : ∀ u, (Ty.tuple []).encode u = [] := fun _ => rfl
  have lay (zs : List Unit) (le : zs.length ≤ 2 ^ 256) (word : BitVec.ofNat 256 zs.length = 0) :
      Lay (fun _ => 0) 64 (2 ^ 256) 0 (.array (.tuple [])) zs 0 0 := by
    simp only [Lay, dyn, Bool.false_eq_true, ↓reduceIte, size, Nat.mul_zero]
    refine ⟨rfl, word.symm, fun _ => le, ?_, by decide⟩
    simp [wordsFrom, nil]
  have wrap : BitVec.ofNat 256 ys.length = 0 := by
    rw [count]
    apply BitVec.eq_of_toNat_eq
    simp
  have same := unique [] ys
    (lay [] (Nat.zero_le _) rfl) (lay ys (Nat.le_of_eq count) wrap)
  have := congrArg List.length same
  rw [count] at this
  simp at this

end Omegyu.Compile.Codec
