import Omegyu.Std.Finance.Settlement.Law

/-! # Conservation for ledgers with finite support

A total covers all accounts, including accounts that have never been
called. The list is a proof witness. The contract needs no enumeration.
-/

namespace Omegyu.Std.Settlement

variable {α : Type} [DecidableEq α] {f : α → U256} {n m : Nat} {a : α} {v : U256}

def Total (f : α → U256) (n : Nat) : Prop :=
  ∃ keys : List α, keys.Nodup ∧ (∀ x, x ∉ keys → f x = 0) ∧
    (keys.map fun x => (f x).toNat).sum = n

omit [DecidableEq α] in
theorem Total.zero (h : ∀ x, f x = 0) : Total f 0 :=
  ⟨[], .nil, fun x _ => h x, rfl⟩

omit [DecidableEq α] in
theorem Total.bound (h : Total f n) (x : α) : (f x).toNat ≤ n := by
  obtain ⟨keys, once, all, rfl⟩ := h
  by_cases mem : x ∈ keys
  · clear all once
    induction keys with
    | nil => contradiction
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)
  · simp [all x mem]

private theorem outside {keys : List α} (absent : a ∉ keys) :
    (keys.map fun x => (Function.update f a v x).toNat) = keys.map fun x => (f x).toNat := by
  apply List.map_congr_left
  intro x mem
  have ne : x ≠ a := fun h => absent (h ▸ mem)
  simp [Function.update, ne]

private theorem changed {keys : List α} (once : keys.Nodup) (mem : a ∈ keys) :
    (keys.map fun x => (Function.update f a v x).toNat).sum + (f a).toNat =
      (keys.map fun x => (f x).toNat).sum + v.toNat := by
  induction keys with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp once
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | inside
    · rw [outside fresh]
      simp [Function.update]
      omega
    · have ne : x ≠ a := fun eq => fresh (eq.symm ▸ inside)
      rw [Nat.add_assoc, Nat.add_assoc, ih tail inside]
      simp [Function.update, ne]

theorem Total.update (h : Total f n) (eq : m + (f a).toNat = n + v.toNat) :
    Total (Function.update f a v) m := by
  obtain ⟨keys, once, all, rfl⟩ := h
  by_cases mem : a ∈ keys
  · refine ⟨keys, once, ?_, ?_⟩
    · intro x absent
      have ne : x ≠ a := fun h => absent (h ▸ mem)
      simp [Function.update, ne, all x absent]
    · exact Nat.add_right_cancel ((changed once mem).trans eq.symm)
  · refine ⟨a :: keys, List.nodup_cons.mpr ⟨mem, once⟩, ?_, ?_⟩
    · intro x absent
      simp only [List.mem_cons, not_or] at absent
      simp [Function.update, absent.1, all x absent.2]
    · simp only [List.map_cons, List.sum_cons, outside mem]
      simp [Function.update]
      rw [all a mem] at eq
      simp at eq
      omega

end Omegyu.Std.Settlement
