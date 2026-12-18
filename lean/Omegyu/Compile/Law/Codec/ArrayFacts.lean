import Omegyu.Compile.Law.Codec.ComponentBase
import Omegyu.Compile.Law.Codec.LayAbiLength
import Omegyu.Compile.Law.Codec.Loop
import Omegyu.Compile.Law.Codec.Allocate

/-!
# What reading an array rests on

Every represented value has its declared width (`Sim.Leaves.length`).
An array takes its count, then its values' heads and tails
(`tailWords_array`).  Words in chunks (`wordsFrom_chunk`), words copied from
the payload (`wordsAt_copied`) and the bound on an array count.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- A type the codec takes has at most `2 ^ 64` words. -/
theorem size_le_of_small : (τ : Ty) → τ.small = true → τ.size ≤ 2 ^ 64
  | .tuple τs _, small => by
    simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
    exact Nat.le_of_lt small.1
  | .vector a n _, small => by
    simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
    exact Nat.le_of_lt small.1
  | .sum τs _ _, small => by
    simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
    simp only [Ty.size, Ty.tagWords_one small.1.1]
    omega
  | .wide k, small => by
    simp only [Ty.small, decide_eq_true_eq] at small
    simp only [Ty.size]
    omega
  | .uint _, _ | .int _, _ | .address, _ | .bool, _ | .fixed _, _ | .bytes, _ | .string, _
  | .array _, _ => by simp [Ty.size]

/-- An array takes its count, then the heads and tails of its values. -/
theorem tailWords_array (a : Ty) (xs : List a.denote) :
    tailWords (.array a) xs =
      1 + if a.dynamic then xs.length + tailsOf a xs else xs.length * a.size := by
  simp only [tailWords, Ty.dynamic, ↓reduceIte, Ty.abi, List.length_cons, Abi.sequence]
  cases dyn : a.dynamic
  · simp only [Bool.false_eq_true, ↓reduceIte, List.length_flatten, List.map_map]
    have each : ∀ x ∈ xs, ((List.length ∘ a.abi) x) = a.size := fun x _ => by
      simp only [Function.comp, Ty.abi_of_static a x dyn, Ty.length_encode a x dyn]
    rw [List.map_congr_left each, List.map_const', List.sum_replicate_nat]
    omega
  · simp only [↓reduceIte, List.length_append, length_offsets, List.length_map,
      List.length_flatten, List.map_map, tailsOf]
    have each : ∀ x ∈ xs, ((List.length ∘ a.abi) x) = tailWords a x := fun x _ => by
      simp [tailWords, dyn]
    rw [List.map_congr_left each]
    omega

/-- The tails before a value of a longer list. -/
theorem tailsBefore_append (a : Ty) (xs ys : List a.denote) (j : Nat) (le : j ≤ xs.length) :
    tailsBefore a (xs ++ ys) j = tailsBefore a xs j := by
  simp only [tailsBefore, List.take_append_of_le_length le]

/-- The tails of a list one longer. -/
theorem tailsOf_append (a : Ty) (xs : List a.denote) (x : a.denote) :
    tailsOf a (xs ++ [x]) = tailsOf a xs + tailWords a x := by
  simp [tailsOf]

/-- A chunk of words. -/
theorem wordsFrom_chunk (W : Nat → U256) (a s i N : Nat) (within : i * s + s ≤ N) :
    ((wordsFrom W a N).drop (i * s)).take s = wordsFrom W (a + 32 * (i * s)) s := by
  have split : N = i * s + (s + (N - i * s - s)) := by omega
  rw [split, wordsFrom_add, wordsFrom_add, List.drop_left' (length_wordsFrom _ _ _),
    List.take_left' (length_wordsFrom _ _ _)]

/-- Words in chunks of `s`, each the words of a value, are the words of
the values in turn. -/
theorem wordsFrom_flatten {α : Type} (W : Nat → U256) (a s : Nat) (enc : α → List U256)
    (len : ∀ x, (enc x).length = s) (xs : List α) :
    wordsFrom W a (xs.length * s) = (xs.map enc).flatten ↔
      ∀ i (lt : i < xs.length), wordsFrom W (a + 32 * (i * s)) s = enc xs[i] := by
  rw [← List.flatMap_def]
  constructor
  · intro same i lt
    rw [← wordsFrom_chunk W a s i (xs.length * s) (by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt), same]
    exact chunk_flatMap enc s len xs i lt
  · intro each
    refine eq_flatMap enc s xs _ (length_wordsFrom _ _ _) fun i lt => ?_
    rw [wordsFrom_chunk W a s i (xs.length * s) (by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt)]
    exact each i lt

/-- Memory holding the payload's bytes holds its words. -/
theorem wordsAt_copied {M : Ir.Memory} {c : Ir.Context} {d : Payload c} {p a n k : Nat}
    (copied : ∀ j < n, M (p + j) = d.bytes (a + j)) (within : 32 * k ≤ n) :
    wordsAt M p k = wordsFrom d.word a k := by
  simp only [wordsAt, wordsFrom]
  apply List.map_congr_left
  intro i mem
  rw [List.mem_range] at mem
  rw [loadWord_wordOf, d.word_eq]
  refine (wordOf_eq_iff _ _ _ _).mpr fun j lt => ?_
  rw [show p + 32 * i + j = p + (32 * i + j) by omega, copied _ (by omega)]
  congr 1
  omega

/-- Values chosen for each index below `n`, as a list. -/
theorem choose_list {α : Type} {P : Nat → α → Prop} :
    (n : Nat) → (∀ i < n, ∃ x, P i x) → ∃ xs : List α, xs.length = n ∧
      ∀ i (lt : i < xs.length), P i xs[i]
  | 0, _ => ⟨[], rfl, fun i lt => absurd lt (Nat.not_lt_zero _)⟩
  | n + 1, each => by
    obtain ⟨xs, len, all⟩ := choose_list n fun i lt => each i (Nat.lt_succ_of_lt lt)
    obtain ⟨x, hx⟩ := each n (Nat.lt_succ_self n)
    refine ⟨xs ++ [x], by simp [len], fun i lt => ?_⟩
    by_cases before : i < xs.length
    · rw [List.getElem_append_left before]
      exact all i before
    · have last : i = xs.length := by simp at lt; omega
      subst last
      rw [List.getElem_append_right (Nat.le_refl _)]
      simpa [len] using hx

/-- What the code has checked of an array in the payload where it reads
its values: the offset `t` at the head, and the count `N` within the data,
at most the words of the data when its values have no words. -/
structure Counted {c : Ir.Context} (d : Payload c) (a : Ty) (b h t N : Nat) : Prop where
  fits : d.stop < 2 ^ 64
  first : d.word (b + h) = BitVec.ofNat 256 t
  count : d.word (b + t) = BitVec.ofNat 256 N
  room : b + t + 32 ≤ d.stop
  most : N ≤ if a.size = 0 then d.limit else d.stop

theorem Counted.small {c : Ir.Context} {d : Payload c} {a : Ty} {b h t N : Nat}
    (counted : Counted d a b h t N) :
    N < 2 ^ 64 := by
  have fits := counted.fits
  have most := counted.most
  split at most <;> (unfold Payload.limit at *; omega)

/-- The count of an array the data holds where it was checked. -/
theorem Counted.length {c : Ir.Context} {d : Payload c} {a : Ty} {b h t N : Nat} {xs : List a.denote}
    (counted : Counted d a b h t N) (lay : Payload.Lays d b (.array a) xs h t) : xs.length = N := by
  simp only [Payload.Lays, Lay] at lay
  obtain ⟨_, count, most, rest⟩ := lay
  have fits := counted.fits
  have lt : xs.length < 2 ^ 64 := by
    by_cases zero : a.size = 0
    · have := most zero
      unfold Payload.limit at this
      omega
    · split at rest
      · omega
      · have := Nat.le_mul_of_pos_right xs.length (Nat.pos_of_ne_zero zero)
        omega
  have same := counted.count.symm.trans count
  have := congrArg BitVec.toNat same
  rw [toNat_lit (by have := counted.small; omega), toNat_lit (by omega)] at this
  exact this.symm

end Omegyu.Compile.Codec
