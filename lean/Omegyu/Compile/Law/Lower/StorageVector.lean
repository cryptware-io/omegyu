import Omegyu.Compile.Law.Lower.StorageProduct
import Omegyu.Compile.Law.Codec.Vector

/-!
# Stored fixed arrays

The emitter unrolls the array one element at a time. The last element
has an empty suffix, represented here by the empty tuple. No zero-length
fixed array is needed in the source language.
-/

namespace Omegyu.Compile.Sim.StorageLaw

open Codec (LeavesEach)

variable {a : Ty} {n : Nat}

theorem vector_image {pos : 0 < n} (xs : (Ty.vector a n pos).denote) :
    (Ty.vector a n pos).image xs = Image.many a.size a.image xs.1 := by
  rw [Ty.image]
  split
  · rfl
  · next h => exact (Image.many_static (Bool.eq_false_iff.mpr h) xs.1).symm

theorem each_cons {M : Ir.Memory} {lo heap : Nat} {x : a.denote} {xs : List a.denote}
    {ws : List U256} :
    LeavesEach M lo heap a (x :: xs) ws ↔
      Leaves M lo heap a x (ws.take a.size) ∧ LeavesEach M lo heap a xs (ws.drop a.size) := by
  constructor
  · rintro ⟨len, each⟩
    refine ⟨by simpa using each 0 (Nat.zero_lt_succ _), ⟨?_, ?_⟩⟩
    · rw [List.length_drop, len, List.length_cons, Nat.succ_mul, Nat.add_sub_cancel]
    · intro i hi
      have elem := each (i + 1) (Nat.succ_lt_succ hi)
      rw [List.getElem_cons_succ, Nat.succ_mul, Nat.add_comm (i * a.size) a.size,
        ← List.drop_drop] at elem
      exact elem
  · rintro ⟨first, rest⟩
    have all := Codec.leavesEach_cons (Leaves.length a x _ first) first rest
    rwa [List.take_append_drop] at all

private def suffix (a : Ty) : Nat → Ty
  | 0 => .unit
  | n + 1 => .vector a (n + 1) (Nat.zero_lt_succ _)

private theorem suffix_value (xs : List a.denote) (len : xs.length = n) :
    ∃ z : (suffix a n).denote,
      (suffix a n).image z = Image.many a.size a.image xs ∧
      ((∀ x ∈ xs, a.StorageFits x) → (suffix a n).StorageFits z) ∧
      ∀ M lo heap ws, Leaves M lo heap (suffix a n) z ws ↔ LeavesEach M lo heap a xs ws := by
  cases n with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    refine ⟨(), ?_, fun _ => trivial, ?_⟩
    · change Image.row [] = _
      funext t w
      simp [Image.many, Image.row]
    · intro M lo heap ws
      change ws = [] ↔ _
      simp [LeavesEach]
  | succ n =>
    refine ⟨⟨xs, len⟩, vector_image _, fun h => h, ?_⟩
    intro M lo heap ws
    simp only [suffix, Leaves, LeavesEach, len]

private theorem vector_parts : Parts (suffix a (n + 1)) a (suffix a n) := by
  rintro ⟨_ | ⟨x, xs⟩, len⟩
  · cases len
  have tail := Nat.succ.inj len
  obtain ⟨z, image, fits, leaves⟩ := suffix_value xs tail
  refine ⟨x, z, ?_, ?_, ?_⟩
  · change (Ty.vector a (n + 1) (Nat.zero_lt_succ _)).image ⟨x :: xs, len⟩ = _
    rw [vector_image, image]
    exact Image.many_cons _ _ _ _
  · intro h
    exact ⟨h x List.mem_cons_self, fits fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
  · intro M lo heap ws
    rw [leaves, ← each_cons]
    simp only [suffix, Leaves, LeavesEach, len]

private theorem suffix_law (elem : StorageLaw a) : (n : Nat) → StorageLaw (suffix a n)
  | 0 => empty
  | n + 1 => by
    have rest := suffix_law elem n
    refine ⟨vector_parts.fetch elem.1 rest.1 ?_, vector_parts.save elem.2 rest.2 ?_⟩
    · intro r slot i use
      cases n <;> rfl
    · intro r slot i ws rest g Q sat
      cases n <;> exact sat

theorem vector {pos : 0 < n} (elem : StorageLaw a) : StorageLaw (.vector a n pos) := by
  cases n with
  | zero => cases pos
  | succ n => exact suffix_law elem (n + 1)

end Omegyu.Compile.Sim.StorageLaw
