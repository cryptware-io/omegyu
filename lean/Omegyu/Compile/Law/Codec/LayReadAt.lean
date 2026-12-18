import Omegyu.Compile.Law.Codec.LayAbiLength

/-!
# Reading an encoding back, its arrays capped

`readAt_dynamic`, `readAllAt_heads`: `Ty.abiAt` reads a dynamic value, and
`Values.abiAt` a tuple, back from its encoding, when the offsets in it are
the numbers they stand for, it lies among the words read, and every array
in it of values of no words has at most `limit` values (`Capped`).  This
is `Logic/Abi.lean`'s `abiAt_dynamic` and `abiAt_heads` with `Capped` in
place of `Ty.sized`, which excludes such arrays: `Ty.abiAt` reads at most
`limit` values of an array, so a capped array is read back whatever its
values' size.  The helpers private there are restated here.
-/

namespace Omegyu.Compile.Codec

open Omegyu.Ty (Holds)

theorem holds_at {f : Nat → U256} {i j : Nat} {ws : List U256} (h : Holds f i ws)
    (e : i = j) : Holds f j ws :=
  e ▸ h

/-- An offset word is read as the offset it was written as. -/
theorem offset_of_word {f : Nat → U256} {i n : Nat} (h : f i = BitVec.ofNat 256 (32 * n))
    (small : 32 * n < 2 ^ 256) : (f i).toNat / 32 = n := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  omega

/-- Encodings laid out one after the other hold each where those before it
end. -/
theorem holds_member {f : Nat → U256} {i : Nat} : (ms : List (List U256)) →
    Holds f i ms.flatten → (k : Nat) → (hk : k < ms.length) →
    Holds f (i + (ms.take k).flatten.length) ms[k]
  | m :: _, h, 0, _ => by
    simpa using (show Holds f i (m ++ _) from h).left
  | m :: ms, h, k + 1, hk => by
    have h' : Holds f i (m ++ ms.flatten) := h
    have := holds_member ms h'.right k (by simpa using hk)
    simpa [Nat.add_assoc] using this

/-- An encoding and those before it lie among the words of all of them. -/
theorem length_member_le : (ms : List (List U256)) → (k : Nat) → (hk : k < ms.length) →
    (ms.take k).flatten.length + ms[k].length ≤ ms.flatten.length
  | _ :: _, 0, _ => by simp only [List.take_zero, List.flatten_nil, List.length_nil,
      List.getElem_cons_zero, List.flatten_cons, List.length_append]; omega
  | m :: ms, k + 1, hk => by
    have := length_member_le ms k (by simpa using hk)
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append,
      List.getElem_cons_succ]
    omega

/-- Encodings of `s` words each take `s` words apiece. -/
theorem length_flatten_take {s : Nat} : (ms : List (List U256)) →
    (∀ m ∈ ms, m.length = s) → (k : Nat) → k ≤ ms.length → (ms.take k).flatten.length = k * s
  | _, _, 0, _ => by simp
  | [], _, _ + 1, hk => by simp at hk
  | m :: ms, each, k + 1, hk => by
    have := length_flatten_take ms (fun m' hm => each m' (by simp [hm])) k
      (by simp at hk; omega)
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append, this,
      each m (by simp), Nat.succ_mul]
    omega

/-- The offset of an encoding counts the words of those before it. -/
theorem getElem_offsets : (ms : List (List U256)) → (tail k : Nat) →
    (hk : k < (Abi.offsets ms tail).length) →
    (Abi.offsets ms tail)[k] = BitVec.ofNat 256 (32 * (tail + (ms.take k).flatten.length))
  | [], _, _, hk => absurd hk (by simp [Abi.offsets])
  | _ :: _, _, 0, _ => by simp [Abi.offsets]
  | m :: ms, tail, k + 1, hk => by
    simp only [Abi.offsets, List.getElem_cons_succ]
    rw [getElem_offsets ms (tail + m.length) k (by simpa [Abi.offsets] using hk)]
    simp [Nat.add_assoc]

/-- Static values take `a.size` words each. -/
theorem length_static_abi {a : Ty} (static : a.dynamic = false) (vs : List a.denote) :
    ∀ m ∈ vs.map a.abi, m.length = a.size := by
  intro m hm
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm
  rw [Ty.abi_of_static a x static, Ty.length_encode a x static]

/-- A static component takes as many words in a head as its encoding has. -/
theorem headSize_abi_static (τ : Ty) (v : τ.denote) (static : τ.dynamic = false) :
    τ.headSize = (τ.abi v).length := by
  simp [Ty.headSize, static, Ty.abi_of_static τ v static, Ty.length_encode τ v static]

mutual
/-- A static component is read from where its words are. -/
theorem readAt_static : (τ : Ty) → (v : τ.denote) → τ.dynamic = false →
    {limit : Nat} → {f : Nat → U256} → {base p : Nat} → Holds f p (τ.abi v) →
    τ.abiAt limit f base p = v
  | .uint _, v, _, _, _, _, _, h | .int _, v, _, _, _, _, _, h | .address, v, _, _, _, _, _, h
  | .bool, v, _, _, _, _, _, h | .fixed _, v, _, _, _, _, _, h
  | .wide _, v, _, _, _, _, _, h => Ty.decodeAt_encode _ v trivial h
  | .tuple τs _, vs, static, limit, f, base, p, h => by
    have s : Values.dynamic τs = false := static
    rw [Ty.abi_of_static _ vs static] at h
    simp only [Ty.abiAt, s, Bool.false_eq_true, ↓reduceIte]
    exact readAllAt_static τs vs s h
  | .sum τs _ _, v, static, limit, f, base, p, h => by
    have s : Values.dynamic τs = false := static
    rw [Ty.abi_of_static _ v static] at h
    have h' : Holds f p (Limbs.ofNat (Ty.tagWords τs.length) (Choice.index τs v)
        ++ Values.words τs (Choice.spread τs v)) := h
    have tag := Ty.toNat_of_holds _ _ p h'.left
    rw [Nat.mod_eq_of_lt (Ty.tag_lt (Choice.index_le τs v))] at tag
    have rest := readAllAt_static τs (Choice.spread τs v) s (limit := limit) (base := base)
      h'.right
    simp only [Limbs.length_ofNat] at rest
    simp only [Ty.abiAt, s, Bool.false_eq_true, ↓reduceIte, tag, rest, Choice.gather_spread]
  | .vector a _ _, ⟨vs, len⟩, static, limit, f, base, p, h => by
    have s : a.dynamic = false := static
    subst len
    apply Subtype.ext
    simp only [Ty.abiAt, s, Bool.false_eq_true, ↓reduceIte]
    apply List.ext_getElem (by simp)
    intro k _ hk
    simp only [List.getElem_map, List.getElem_range]
    have hs : Holds f p (vs.map a.abi).flatten := by simpa [Ty.abi, Abi.sequence, s] using h
    have hk' : k < (vs.map a.abi).length := by simpa using hk
    have at_k := holds_member _ hs k hk'
    rw [length_flatten_take _ (length_static_abi s vs) k (Nat.le_of_lt hk'), List.getElem_map]
      at at_k
    exact readAt_static a vs[k] s at_k
  | .bytes, _, static, _, _, _, _, _ | .string, _, static, _, _, _, _, _
  | .array _, _, static, _, _, _, _, _ => by cases static
/-- Static values are read from where their words are. -/
theorem readAllAt_static : (τs : List Ty) → (vs : Values τs) →
    Values.dynamic τs = false → {limit : Nat} → {f : Nat → U256} → {base p : Nat} →
    Holds f p (Values.words τs vs) → Values.abiAt τs limit f base p = vs
  | [], (), _, _, _, _, _, _ => rfl
  | τ :: τs, (x, xs), static, limit, f, base, p, h => by
    simp only [Values.dynamic, Bool.or_eq_false_iff] at static
    show (τ.abiAt limit f base p, Values.abiAt τs limit f base (p + τ.headSize)) = (x, xs)
    have first : Holds f p (τ.abi x) := by rw [Ty.abi_of_static τ x static.1]; exact h.left
    rw [readAt_static τ x static.1 first,
      readAllAt_static τs xs static.2 (holds_at h.right (by
        rw [headSize_abi_static τ x static.1, Ty.abi_of_static τ x static.1]))]
end

mutual
/-- A dynamic component is read from where its offset points, when the
offsets in its encoding are the numbers they stand for, its encoding lies
among the words read and its arrays are capped. -/
theorem readAt_dynamic : (τ : Ty) → (v : τ.denote) → τ.dynamic = true →
    {limit : Nat} → limit < 2 ^ 256 → Capped limit τ v → {f : Nat → U256} → {p : Nat} →
    32 * (τ.abi v).length < 2 ^ 256 → (τ.abi v).length ≤ limit → Holds f p (τ.abi v) →
    {base head : Nat} → base + (f head).toNat / 32 = p → τ.abiAt limit f base head = v
  | .bytes, v, _, limit, _, _, f, p, small, within, h, base, head, loc
  | .string, v, _, limit, _, _, f, p, small, within, h, base, head, loc => by
    simp only [Ty.abi, Ty.encode, List.length_cons, Bytes.length_pack] at small within h
    have fits : v.length < 2 ^ 256 := by omega
    have len : (f p).toNat = v.length := by
      rw [h.head, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    have le : v.length ≤ 32 * limit := by omega
    simp only [Ty.abiAt, Bytes.within, loc, len, le, ↓reduceIte]
    exact Ty.read_of_holds fits h
  | .tuple τs _, vs, dyn, limit, bound, capped, f, p, small, within, h, base, head, loc => by
    have d : Values.dynamic τs = true := dyn
    have shape : (Ty.tuple τs _).abi vs
        = Values.heads τs vs (Values.headSize τs) ++ Values.tails τs vs := rfl
    rw [shape] at small within h
    simp only [List.length_append, length_heads] at small within
    simp only [Ty.abiAt, d, ↓reduceIte, loc]
    exact readAllAt_heads τs vs (Values.headSize τs) bound capped (base := p) (head := p) h.left
      (by simpa [length_heads] using h.right) (by omega) (by omega)
  | .sum τs ns l, v, dyn, limit, bound, capped, f, p, small, within, h, base, head, loc => by
    have d : Values.dynamic τs = true := dyn
    have shape : (Ty.sum τs ns l).abi v
        = Limbs.ofNat (Ty.tagWords τs.length) (Choice.index τs v)
          ++ (Values.heads τs (Choice.spread τs v) (Ty.tagWords τs.length + Values.headSize τs)
            ++ Values.tails τs (Choice.spread τs v)) := by
      simp only [Ty.abi, List.append_assoc]
    rw [shape] at small within h
    simp only [List.length_append, Limbs.length_ofNat, length_heads] at small within
    have tag := Ty.toNat_of_holds _ _ p h.left
    rw [Nat.mod_eq_of_lt (Ty.tag_lt (Choice.index_le τs v))] at tag
    have rest := h.right
    simp only [Limbs.length_ofNat] at rest
    simp only [Ty.abiAt, d, ↓reduceIte, loc, tag]
    rw [readAllAt_heads τs (Choice.spread τs v) (Ty.tagWords τs.length + Values.headSize τs)
      bound capped (base := p) (head := p + Ty.tagWords τs.length) rest.left
      (holds_at rest.right (by simp only [length_heads]; omega)) (by omega) (by omega)]
    exact Choice.gather_spread τs v
  | .array a, v, _, limit, bound, ⟨zero, each⟩, f, p, small, within, h, base, head, loc => by
    have shape : (Ty.array a).abi v
        = BitVec.ofNat 256 v.length :: Abi.sequence a.dynamic (v.map a.abi) := rfl
    rw [shape] at small within h
    simp only [List.length_cons] at small within
    have le : v.length ≤ limit := by
      by_cases z : a.size = 0
      · exact zero z
      · have count : v.length ≤ (Abi.sequence a.dynamic (v.map a.abi)).length := by
          cases ha : a.dynamic
          · have all := length_flatten_take _ (length_static_abi ha v) _ (Nat.le_refl _)
            rw [List.take_of_length_le (Nat.le_refl _), List.length_map] at all
            simp only [Abi.sequence, Bool.false_eq_true, ↓reduceIte, all]
            exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero z)
          · simp only [Abi.sequence, ↓reduceIte, List.length_append, length_offsets,
              List.length_map]
            omega
        omega
    have len : (f p).toNat = v.length := by
      rw [h.head, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Ty.abiAt, loc, len, le, ↓reduceIte]
    apply List.ext_getElem (by simp)
    intro k _ hk
    simp only [List.getElem_map, List.getElem_range]
    have hk' : k < (v.map a.abi).length := by simpa using hk
    have hs := h.tail
    cases ha : a.dynamic
    · simp only [Abi.sequence, ha, Bool.false_eq_true, ↓reduceIte] at hs
      have at_k := holds_member _ hs k hk'
      rw [length_flatten_take _ (length_static_abi ha v) k (Nat.le_of_lt hk'),
        List.getElem_map] at at_k
      rw [show a.headSize = a.size by simp [Ty.headSize, ha]]
      exact readAt_static a v[k] ha at_k
    · simp only [Abi.sequence, ha, ↓reduceIte] at hs small within
      simp only [List.length_append, length_offsets] at small within
      have word := hs.left k (by rw [length_offsets]; exact hk')
      rw [getElem_offsets] at word
      have below := length_member_le _ k hk'
      have off : (f (p + 1 + k)).toNat / 32
          = (v.map a.abi).length + ((v.map a.abi).take k).flatten.length :=
        offset_of_word word (by omega)
      have at_k := holds_member _ hs.right k hk'
      rw [List.getElem_map] at at_k below
      rw [show a.headSize = 1 by simp [Ty.headSize, ha], Nat.mul_one]
      exact readAt_dynamic a v[k] ha bound (each _ (List.getElem_mem _)) (by omega) (by omega)
        at_k (by rw [off, length_offsets]; omega)
  | .vector a _ pos, ⟨v, len⟩, dyn, limit, bound, each, f, p, small, within, h, base, head,
      loc => by
    have ha : a.dynamic = true := dyn
    subst len
    have shape : (Ty.vector a v.length pos).abi ⟨v, rfl⟩
        = Abi.offsets (v.map a.abi) (v.map a.abi).length ++ (v.map a.abi).flatten := by
      simp [Ty.abi, Abi.sequence, ha]
    rw [shape] at small within h
    simp only [List.length_append, length_offsets] at small within
    apply Subtype.ext
    simp only [Ty.abiAt, ha, ↓reduceIte, loc]
    apply List.ext_getElem (by simp)
    intro k _ hk
    simp only [List.getElem_map, List.getElem_range]
    have hk' : k < (v.map a.abi).length := by simpa using hk
    have word := h.left k (by rw [length_offsets]; exact hk')
    rw [getElem_offsets] at word
    have below := length_member_le _ k hk'
    have off : (f (p + k)).toNat / 32
        = (v.map a.abi).length + ((v.map a.abi).take k).flatten.length :=
      offset_of_word word (by omega)
    have at_k := holds_member _ h.right k hk'
    rw [List.getElem_map] at at_k below
    exact readAt_dynamic a v[k] ha bound (each _ (List.getElem_mem _)) (by omega) (by omega)
      at_k (by rw [off, length_offsets]; omega)
  | .uint _, _, dyn, _, _, _, _, _, _, _, _, _, _, _
  | .int _, _, dyn, _, _, _, _, _, _, _, _, _, _, _
  | .address, _, dyn, _, _, _, _, _, _, _, _, _, _, _
  | .bool, _, dyn, _, _, _, _, _, _, _, _, _, _, _
  | .fixed _, _, dyn, _, _, _, _, _, _, _, _, _, _, _
  | .wide _, _, dyn, _, _, _, _, _, _, _, _, _, _, _ => by cases dyn
/-- A tuple is read from its head and its tail, when the offsets in them
are the numbers they stand for, its tail lies among the words read and its
arrays are capped. -/
theorem readAllAt_heads : (τs : List Ty) → (vs : Values τs) →
    (tail : Nat) → {limit : Nat} → limit < 2 ^ 256 → CappedAll limit τs vs →
    {f : Nat → U256} →
    {base head : Nat} → Holds f head (Values.heads τs vs tail) →
    Holds f (base + tail) (Values.tails τs vs) →
    32 * (tail + (Values.tails τs vs).length) < 2 ^ 256 →
    tail + (Values.tails τs vs).length ≤ limit → Values.abiAt τs limit f base head = vs
  | [], (), _, _, _, _, _, _, _, _, _, _, _ => rfl
  | τ :: τs, (x, xs), tail, limit, bound, capped, f, base, head, hh, ht, small, within => by
    show (τ.abiAt limit f base head, Values.abiAt τs limit f base (head + τ.headSize)) = (x, xs)
    by_cases d : τ.dynamic
    · simp only [Values.heads, Values.tails, d, ↓reduceIte, List.length_append]
        at hh ht small within
      have off : (f head).toNat / 32 = tail := offset_of_word hh.head (by omega)
      have one : τ.headSize = 1 := by simp [Ty.headSize, d]
      rw [one,
        readAt_dynamic τ x d bound capped.1 (p := base + tail) (by omega) (by omega) ht.left
          (by rw [off]),
        readAllAt_heads τs xs (tail + (τ.abi x).length) bound capped.2 (base := base) hh.tail
          (holds_at ht.right (by omega)) (by omega) (by omega)]
    · have s : τ.dynamic = false := by simpa using d
      simp only [Values.heads, Values.tails, d, Bool.false_eq_true, ↓reduceIte]
        at hh ht small within
      rw [readAt_static τ x s hh.left,
        readAllAt_heads τs xs tail bound capped.2 (head := head + τ.headSize)
          (holds_at hh.right (by rw [headSize_abi_static τ x s])) ht small within]
end

end Omegyu.Compile.Codec
