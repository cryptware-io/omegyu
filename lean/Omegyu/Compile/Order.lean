/-!
# Kernel reduction of selector ordering

The library merge sort recurses by accessibility proofs that do not
reduce in the kernel. Structural recursion on the input lengths gives
the same function by its equations. The compiler uses the library
implementation through the checked function equality below.

With the unmodified control passing, reversing the comparison broke
`interleave_eq` and starting with zero fuel broke `sortForDispatch_eq`.
-/

namespace Omegyu.Compile

open List.MergeSort.Internal (splitInTwo)

variable {α : Type u} (le : α → α → Bool)

private def interleave : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
    if le x y then x :: interleave n xs (y :: ys)
    else y :: interleave n (x :: xs) ys

private theorem interleave_eq (n : Nat) (xs ys : List α) (enough : xs.length + ys.length ≤ n) :
    interleave le n xs ys = xs.merge ys le := by
  induction n generalizing xs ys with
  | zero =>
    simp at enough
    obtain ⟨rfl, rfl⟩ := enough
    rw [interleave, List.merge.eq_1]
    rfl
  | succ n ih =>
    cases xs with
    | nil => rw [interleave, List.merge.eq_1]
    | cons x xs =>
      cases ys with
      | nil => rw [interleave, List.merge.eq_2] <;> simp
      | cons y ys =>
        rw [interleave, List.merge.eq_3, ih xs (y :: ys) (by simp_all only [List.length_cons]; omega),
          ih (x :: xs) ys (by simp_all only [List.length_cons]; omega)]

private def order : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | n + 1, x :: y :: xs =>
    let parts := splitInTwo ⟨x :: y :: xs, rfl⟩
    interleave le (n + 1) (order n parts.1.val) (order n parts.2.val)

private theorem order_eq (n : Nat) (xs : List α) (enough : xs.length ≤ n) :
    order le n xs = xs.mergeSort le := by
  induction n generalizing xs with
  | zero =>
    simp at enough
    subst xs
    rw [order, List.mergeSort.eq_1]
  | succ n ih =>
    match xs with
    | [] => rw [order, List.mergeSort.eq_1]
    | [x] => rw [order, List.mergeSort.eq_2]
    | x :: y :: xs =>
      let parts := splitInTwo ⟨x :: y :: xs, rfl⟩
      have left := parts.1.property
      have right := parts.2.property
      simp only [List.length_cons] at enough left right
      rw [order, List.mergeSort.eq_3, ih parts.1.val (by omega), ih parts.2.val (by omega)]
      apply interleave_eq
      rw [List.length_mergeSort, List.length_mergeSort]
      omega

def sortForDispatch (xs : List α) (before : α → α → Bool) : List α :=
  order before xs.length xs

@[csimp] theorem sortForDispatch_eq : @sortForDispatch = @List.mergeSort.{u} := by
  funext α xs before
  exact order_eq before xs.length xs (Nat.le_refl _)

end Omegyu.Compile
