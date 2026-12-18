import Omegyu.Compile.Law.Codec.Basic

/-!
# The types the codec's laws cover

`Ty.small` (`Compile/Codec.lean`, which refuses to compile other types):
every sum in the type has fewer than `2 ^ 256` alternatives, so one tag
word (`Ty.tagWords`), and every tuple, sum, fixed array and wide integer
in it fewer than `2 ^ 64` words.  Then a type's leaves (`leaves`) are as
many as its words where code holds it (`Ty.size`, `length_leaves`), and
the zero of every type is words of zeros (`encode_zero`).
-/

namespace Omegyu

theorem Values.small_cons {τ : Ty} {τs : List Ty} :
    Values.small (τ :: τs) = true ↔ τ.small = true ∧ Values.small τs = true := by
  simp [Values.small]

theorem Ty.tagWords_one {n : Nat} (lt : n < 2 ^ 256) : Ty.tagWords n = 1 := by
  simp [Ty.tagWords, Nat.div_eq_of_lt lt]

/-- The zero of every type is words of zeros. -/
theorem Limbs.ofNat_zero : (count : Nat) → Limbs.ofNat count 0 = List.replicate count 0
  | 0 => rfl
  | count + 1 => by simp [Limbs.ofNat, Limbs.ofNat_zero count, List.replicate_succ]

theorem flatMap_replicate_zeros {α : Type} {f : α → List U256} {z : α} {k : Nat}
    (zeros : f z = List.replicate k 0) :
    (n : Nat) → (List.replicate n z).flatMap f = List.replicate (n * k) 0
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatMap_cons, flatMap_replicate_zeros zeros n, zeros,
      List.replicate_append_replicate, Nat.succ_mul, Nat.add_comm]

mutual
theorem Ty.encode_zero : (τ : Ty) → τ.encode τ.zero = List.replicate τ.size 0
  | .uint n => show [(0#n.val).setWidth 256] = [0] by simp
  | .int n => show [(0#n.val).signExtend 256] = [0] by
      simp only [List.cons.injEq, and_true]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.signExtend]
  | .address => show [(0#160).setWidth 256] = [0] by simp
  | .fixed n => show [(0#(8 * n.val)).setWidth 256 <<< (256 - 8 * n.val)] = [0] by simp
  | .bool => rfl
  | .bytes | .string | .array _ => by simp [Ty.encode, Ty.zero, Ty.size, Bytes.pack]
  | .wide k => by simp [Ty.encode, Ty.zero, Ty.size, Limbs.ofNat_zero]
  | .tuple τs _ => by simp only [Ty.encode, Ty.zero, Ty.size]; exact Values.words_zero τs
  | .vector a n _ => by
    simp only [Ty.encode, Ty.zero, Ty.size]
    exact flatMap_replicate_zeros (Ty.encode_zero a) n
  | .sum τs _ _ => by
    simp only [Ty.encode, Ty.zero, Ty.size]
    rw [Choice.index_zero, Choice.spread_zero, Limbs.ofNat_zero, Values.words_zero,
      List.replicate_append_replicate]
theorem Values.words_zero : (τs : List Ty) →
    Values.words τs (Values.zero τs) = List.replicate (Values.size τs) 0
  | [] => rfl
  | τ :: τs => by
    simp only [Values.words, Values.zero, Values.size]
    rw [Ty.encode_zero τ, Values.words_zero τs, List.replicate_append_replicate]
theorem Choice.index_zero : (τs : List Ty) → Choice.index τs (Choice.zero τs) = 0
  | [] | [_] | _ :: _ :: _ => rfl
theorem Choice.spread_zero : (τs : List Ty) → Choice.spread τs (Choice.zero τs) = Values.zero τs
  | [] | [_] | _ :: _ :: _ => rfl
end

end Omegyu

namespace Omegyu.Compile

mutual
/-- A small type has as many leaves as words where code holds it. -/
theorem length_leaves : (τ : Ty) → τ.small = true → (leaves τ).length = τ.size
  | .tuple τs _, small => by
    simp only [Ty.small, Bool.and_eq_true] at small
    simp only [leaves, Ty.size]
    exact length_leavesAll τs small.2
  | .vector a n _, small => by
    simp only [Ty.small, Bool.and_eq_true] at small
    simp only [leaves, Ty.size, List.length_flatten, List.map_replicate, List.sum_replicate_nat,
      length_leaves a small.2]
  | .wide k, _ => by simp [leaves, Ty.size]
  | .sum τs _ _, small => by
    simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
    simp only [leaves, Ty.size, List.length_cons, length_leavesAll τs small.2,
      Ty.tagWords_one small.1.1]
    omega
  | .uint _, _ | .int _, _ | .address, _ | .bool, _ | .fixed _, _ | .bytes, _ | .string, _
  | .array _, _ => rfl
theorem length_leavesAll : (τs : List Ty) → Values.small τs = true →
    (leavesAll τs).length = Values.size τs
  | [], _ => rfl
  | τ :: τs, small => by
    rw [Values.small_cons] at small
    simp only [leavesAll, List.length_append, Values.size, length_leaves τ small.1,
      length_leavesAll τs small.2]
end

end Omegyu.Compile
