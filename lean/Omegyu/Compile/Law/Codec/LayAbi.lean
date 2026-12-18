import Omegyu.Compile.Law.Codec.LayAbiEach

/-!
# `Lay` against the ABI's encoding

`lay_iff`: a dynamic component of a type the codec takes is laid out at
`b` (`Lay`) exactly when its head word is the offset `t` and the words from
`b + t` are its encoding, below `stop`, its arrays capped (`Enc`).
`layAll_iff`: components laid out from word `h` of the head and word `T`
of the tail exactly when the words there are the ABI's head and tails of
them (`Values.heads`, `Values.tails`).  `Ty.small` gives a sum one tag
word, which `Lay` reads.
-/

namespace Omegyu.Compile.Codec

mutual
/-- A dynamic component laid out, against its offset and encoding. -/
theorem lay_iff (W : Nat → U256) (stop limit : Nat) : (τ : Ty) → τ.small = true →
    τ.dynamic = true → (x : τ.denote) → (b h t : Nat) →
    (Lay W stop limit b τ x h t ↔
      W (b + h) = BitVec.ofNat 256 t ∧ Enc W stop limit (b + t) τ x)
  | .bytes, _, _, x, b, h, t | .string, _, _, x, b, h, t => by
    simp only [Lay, Enc, Texted, Capped, and_true, Ty.abi, Ty.encode, List.length_cons,
      Bytes.length_pack, chunks]
    constructor
    · rintro ⟨first, words, ends⟩
      exact ⟨first, words, by omega⟩
    · rintro ⟨first, words, ends⟩
      exact ⟨first, words, by omega⟩
  | .tuple τs ns, small, dyn, xs, b, h, t => by
    have d : Values.dynamic τs = true := dyn
    simp only [Ty.small, Bool.and_eq_true] at small
    have all := layAll_iff W stop limit τs small.2 xs (b + t) 0 (Values.headSize τs)
    simp only [Nat.mul_zero, Nat.add_zero] at all
    simp only [Lay, d, ↓reduceIte, Enc, Capped, Ty.abi]
    rw [all, List.length_append, length_heads,
      wordsFrom_append_iff _ _ _ _ _ _ (length_heads τs xs _)]
    constructor
    · rintro ⟨first, hs, ts, ends, capped⟩
      exact ⟨first, ⟨hs, ts⟩, by omega, capped⟩
    · rintro ⟨first, ⟨hs, ts⟩, ends, capped⟩
      exact ⟨first, hs, ts, by omega, capped⟩
  | .vector a n p, small, dyn, xs, b, h, t => by
    have d : a.dynamic = true := dyn
    simp only [Ty.small, Bool.and_eq_true] at small
    obtain ⟨vs, len⟩ := xs
    subst len
    have each := each_iff a d (fun y b h t => lay_iff W stop limit a small.2 d y b h t)
      (b + t) vs 0 vs.length
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at each
    simp only [Lay, d, ↓reduceIte, Enc, Capped, Ty.abi, Abi.sequence, List.length_map]
    rw [List.length_append, length_offsets, List.length_map,
      wordsFrom_append_iff _ _ _ _ _ _ (by rw [length_offsets, List.length_map]), each]
    constructor
    · rintro ⟨first, offsets, flat, ends, capped⟩
      exact ⟨first, ⟨offsets, flat⟩, by omega, capped⟩
    · rintro ⟨first, ⟨offsets, flat⟩, ends, capped⟩
      exact ⟨first, offsets, flat, by omega, capped⟩
  | .array a, small, _, xs, b, h, t => by
    simp only [Ty.small] at small
    cases d : a.dynamic
    · have flat : xs.map a.abi = xs.map a.encode :=
        List.map_congr_left fun y _ => Ty.abi_of_static a y d
      simp only [Lay, d, Bool.false_eq_true, ↓reduceIte, Enc, Capped, Ty.abi, Abi.sequence,
        List.length_cons, flat]
      have len : (xs.map a.encode).flatten.length = xs.length * a.size := by
        rw [← flat, length_flatten_static d]
      rw [wordsFrom_succ, List.cons.injEq, len]
      constructor
      · rintro ⟨first, count, zero, words, ends⟩
        exact ⟨first, ⟨count, words⟩, by omega, zero,
          fun y _ => capped_of_static limit a y d⟩
      · rintro ⟨first, ⟨count, words⟩, ends, zero, _⟩
        exact ⟨first, count, zero, words, by omega⟩
    · have each := each_iff a d (fun y b h t => lay_iff W stop limit a small d y b h t)
        (b + t + 32) xs 0 xs.length
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at each
      simp only [Lay, d, ↓reduceIte, Enc, Capped, Ty.abi, Abi.sequence, List.length_cons,
        List.length_append, length_offsets, List.length_map]
      rw [wordsFrom_succ, List.cons.injEq,
        wordsFrom_append_iff _ _ _ _ _ _ (by rw [length_offsets, List.length_map]), each]
      constructor
      · rintro ⟨first, count, zero, offsets, flat, ends, capped⟩
        exact ⟨first, ⟨count, offsets, flat⟩, by omega, zero, capped⟩
      · rintro ⟨first, ⟨count, offsets, flat⟩, ends, zero, capped⟩
        exact ⟨first, count, zero, offsets, flat, by omega, capped⟩
  | .sum τs ns l, small, dyn, v, b, h, t => by
    have d : Values.dynamic τs = true := dyn
    simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
    have all := layAll_iff W stop limit τs small.2 (Choice.spread τs v) (b + t) 1
      (1 + Values.headSize τs)
    simp only [Nat.mul_one] at all
    simp only [Lay, d, ↓reduceIte, Enc, Capped, Ty.abi, tagWords_one small.1.1, Limbs.ofNat,
      Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.cons_append,
      List.nil_append, List.length_cons, List.length_append, length_heads]
    rw [all, wordsFrom_succ, List.cons.injEq,
      wordsFrom_append_iff _ _ _ _ _ _ (length_heads τs _ _),
      show b + t + 32 * (1 + Values.headSize τs) = b + t + 32 + 32 * Values.headSize τs by
        omega]
    constructor
    · rintro ⟨first, tag, hs, ts, ends, capped⟩
      exact ⟨first, ⟨tag, hs, ts⟩, by omega, capped⟩
    · rintro ⟨first, ⟨tag, hs, ts⟩, ends, capped⟩
      exact ⟨first, tag, hs, ts, by omega, capped⟩
  | .uint _, _, dyn, _, _, _, _ | .int _, _, dyn, _, _, _, _ | .wide _, _, dyn, _, _, _, _
  | .address, _, dyn, _, _, _, _ | .bool, _, dyn, _, _, _, _ | .fixed _, _, dyn, _, _, _, _ =>
    by cases dyn
/-- Components laid out, against the ABI's head and tails of them. -/
theorem layAll_iff (W : Nat → U256) (stop limit : Nat) : (τs : List Ty) →
    Values.small τs = true → (xs : Values τs) → (b h T : Nat) →
    (LayAll W stop limit b τs xs (32 * h) (32 * T) ↔
      wordsFrom W (b + 32 * h) (Values.headSize τs) = Values.heads τs xs T ∧
      wordsFrom W (b + 32 * T) (Values.tails τs xs).length = Values.tails τs xs ∧
      b + 32 * T + 32 * (Values.tails τs xs).length ≤ stop ∧ CappedAll limit τs xs)
  | [], _, (), b, h, T => by
    simp [LayAll, Values.heads, Values.tails, Values.headSize, wordsFrom, CappedAll]
  | τ :: τs, small, (x, xs), b, h, T => by
    simp only [Values.small, Bool.and_eq_true] at small
    cases d : τ.dynamic
    · have ih := layAll_iff W stop limit τs small.2 xs b (h + τ.size) T
      have len := Ty.length_encode τ x d
      simp only [LayAll, Values.heads, Values.tails, Values.headSize, List.map_cons,
        List.sum_cons, Ty.headSize, d, Bool.false_eq_true, ↓reduceIte, Ty.abi_of_static τ x d,
        tailWords_static d, Nat.mul_zero, Nat.add_zero, CappedAll]
      rw [lay_static d, show 32 * h + 32 * τ.size = 32 * (h + τ.size) by omega, ih,
        wordsFrom_append_iff _ _ _ _ _ _ len,
        show b + 32 * (h + τ.size) = b + 32 * h + 32 * τ.size by omega]
      constructor
      · rintro ⟨e, hs, ts, ends, capped⟩
        exact ⟨⟨e, hs⟩, ts, ends, capped_of_static limit τ x d, capped⟩
      · rintro ⟨⟨e, hs⟩, ts, ends, _, capped⟩
        exact ⟨e, hs, ts, ends, capped⟩
    · have ih := layAll_iff W stop limit τs small.2 xs b (h + 1) (T + (τ.abi x).length)
      simp only [LayAll, Values.heads, Values.tails, Values.headSize, List.map_cons,
        List.sum_cons, Ty.headSize, d, ↓reduceIte, tailWords_dynamic d, CappedAll]
      rw [lay_iff W stop limit τ small.1 d x b (32 * h) (32 * T),
        show 32 * h + 32 * 1 = 32 * (h + 1) by omega,
        show 32 * T + 32 * (τ.abi x).length = 32 * (T + (τ.abi x).length) by omega, ih,
        Nat.add_comm 1, wordsFrom_succ, List.cons.injEq, List.length_append,
        wordsFrom_append_iff _ _ _ _ _ _ rfl,
        show b + 32 * h + 32 = b + 32 * (h + 1) by omega,
        show b + 32 * T + 32 * (τ.abi x).length = b + 32 * (T + (τ.abi x).length) by omega]
      unfold Enc
      constructor
      · rintro ⟨⟨first, enc, ends, capped⟩, hs, ts, ends', capped'⟩
        exact ⟨⟨first, hs⟩, ⟨enc, ts⟩, by omega, capped, capped'⟩
      · rintro ⟨⟨first, hs⟩, ⟨enc, ts⟩, ends, capped, capped'⟩
        exact ⟨⟨first, enc, by omega, capped⟩, hs, ts, by omega, capped'⟩
end

end Omegyu.Compile.Codec
