import Omegyu.Lang.Semantics
import Omegyu.Logic.Encoding

/-!
# Values on the wire, read back

The ABI's encoding of values is read back as the same values, whatever
follows it; words are accepted as some values only when they start with
the encoding of those values, so two readings of the same words agree and
an encoding has one reading; and static values are encoded as their words
in order, which is what code computes with.

The round trip asks that the encoding be shorter than 2^256 bytes, so that
its offsets are the numbers they stand for.  No call data or returned data
an EVM can hold fails that.

It also asks that the types be sized (`Ty.sized`): every array has values
of at least one word, as in Solidity.  Without that it is false: five
units as `[array unit]` are encoded as `[32, 5]`, two words, and read back
as no units, since five values are more than the words read; and arrays of
units whose lengths differ by 2^256 are encoded alike.

Changes to the definitions that these proofs reject, each made and undone
on 2026-12-12:

| Change | Rejected by |
|---|---|
| `Values.decode` accepts whatever it read | `decode_sound` |
| `Values.heads` gives every tail the first tail's offset | `decode_encode` |
| `Bytes.within` compares the length with the words, not their bytes | `decode_encode` |
| `Ty.abiAt` reads an array's value `k` one word early, over its length | `decode_encode` |
| `Abi.offsets` counts an array's offsets from its length word | `decode_encode` |
| `Ty.sized` accepts arrays of values of no words | `decode_encode` |
| `Ty.abiAt` reads a wide integer one word on | `decode_encode` |
| `Ty.abiAt` reads a signed integer one word on | `abiAt_static`, so `decode_encode` |
| `Args.encoded` carries dynamic arguments as words without a head | `encoded_eq_encode` |

Made and undone on 2026-12-13, when tuples of any number of members and
fixed arrays replaced the pair (whose row, a static pair's second member
read one word on, the third below replaces):

| Change | Rejected by |
|---|---|
| `Ty.abi` writes a dynamic fixed array without offsets | `abiAt_dynamic` |
| `Ty.abiAt` reads a static fixed array's value `k` at word `k` | `abiAt_static` |
| `Ty.abiAt` reads a static tuple from one word on | `abiAt_static` |
| `Ty.abiAt` reads a dynamic tuple from one word past its offset | `abiAt_dynamic` |
| `Ty.abi` writes a fixed array's values last first | `abi_of_static`, `abiAt_static` |

Made and undone on 2026-12-13, for sums, the tuple of the tag and the
alternatives:

| Change | Rejected by |
|---|---|
| `Ty.abiAt` reads a dynamic sum's alternatives from its tag's word | `abiAt_dynamic` |
| `Ty.abi` counts a sum's offsets from after its tag | `abiAt_dynamic` |

`abiAt_static` and `abiAt_dynamic` are the cases of `decode_encode`.
-/

namespace Omegyu

namespace Ty

mutual
/-- A static value's encoding is its words. -/
theorem abi_of_static : (τ : Ty) → (v : τ.denote) → τ.dynamic = false →
    τ.abi v = τ.encode v
  | uint _, _, _ | int _, _, _ | address, _, _ | bool, _, _ | fixed _, _, _
  | wide _, _, _ => rfl
  | tuple τs _, vs, static => by
    have ⟨h, t⟩ := Values.heads_of_static τs vs (Values.headSize τs) static
    simp only [abi, encode, h, t, List.append_nil]
  | sum τs _ _, v, static => by
    have ⟨h, t⟩ := Values.heads_of_static τs (Choice.spread τs v)
      (tagWords τs.length + Values.headSize τs) static
    simp only [abi, encode, h, t, List.append_nil]
  | vector a _ _, ⟨vs, _⟩, static => by
    have s : a.dynamic = false := static
    have each : vs.map a.abi = vs.map a.encode :=
      List.map_congr_left fun v _ => abi_of_static a v s
    simp [abi, encode, Abi.sequence, s, each, List.flatMap_def]
  | bytes, _, static | string, _, static | array _, _, static => by cases static
/-- Static values have their words as their head and nothing as their tail. -/
theorem _root_.Omegyu.Values.heads_of_static : (τs : List Ty) → (vs : Values τs) →
    (tail : Nat) → Values.dynamic τs = false →
    Values.heads τs vs tail = Values.words τs vs ∧ Values.tails τs vs = []
  | [], _, _, _ => ⟨rfl, rfl⟩
  | τ :: τs, (x, xs), tail, static => by
    simp only [Values.dynamic, Bool.or_eq_false_iff] at static
    have ⟨h, t⟩ := Values.heads_of_static τs xs tail static.2
    simp [Values.heads, Values.tails, Values.words, static.1, abi_of_static τ x static.1, h, t]
end

/-- A static component takes as many words in a head as its encoding has. -/
private theorem headSize_of_static (τ : Ty) (v : τ.denote) (static : τ.dynamic = false) :
    τ.headSize = (τ.abi v).length := by
  simp [headSize, static, abi_of_static τ v static, length_encode τ v static]

/-- Words held from an index are held from an equal one. -/
private theorem Holds.at {f : Nat → U256} {i j : Nat} {ws : List U256} (h : Holds f i ws)
    (e : i = j) : Holds f j ws :=
  e ▸ h

/-- An offset word is read as the offset it was written as. -/
private theorem offset_of {f : Nat → U256} {i n : Nat} (h : f i = BitVec.ofNat 256 (32 * n))
    (small : 32 * n < 2 ^ 256) : (f i).toNat / 32 = n := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  omega

/-- Encodings laid out one after the other hold each where those before it
end. -/
private theorem Holds.member {f : Nat → U256} {i : Nat} : (ms : List (List U256)) →
    Holds f i ms.flatten → (k : Nat) → (hk : k < ms.length) →
    Holds f (i + (ms.take k).flatten.length) ms[k]
  | m :: _, h, 0, _ => by
    simpa using (show Holds f i (m ++ _) from h).left
  | m :: ms, h, k + 1, hk => by
    have h' : Holds f i (m ++ ms.flatten) := h
    have := Holds.member ms h'.right k (by simpa using hk)
    simpa [Nat.add_assoc] using this

/-- An encoding and those before it lie among the words of all of them. -/
private theorem length_member_le : (ms : List (List U256)) → (k : Nat) → (hk : k < ms.length) →
    (ms.take k).flatten.length + ms[k].length ≤ ms.flatten.length
  | _ :: _, 0, _ => by simp only [List.take_zero, List.flatten_nil, List.length_nil,
      List.getElem_cons_zero, List.flatten_cons, List.length_append]; omega
  | m :: ms, k + 1, hk => by
    have := length_member_le ms k (by simpa using hk)
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append,
      List.getElem_cons_succ]
    omega

/-- Encodings of `s` words each take `s` words apiece. -/
private theorem length_flatten_take {s : Nat} : (ms : List (List U256)) →
    (∀ m ∈ ms, m.length = s) → (k : Nat) → k ≤ ms.length → (ms.take k).flatten.length = k * s
  | _, _, 0, _ => by simp
  | [], _, _ + 1, hk => by simp at hk
  | m :: ms, each, k + 1, hk => by
    have := length_flatten_take ms (fun m' hm => each m' (by simp [hm])) k
      (by simp at hk; omega)
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append, this,
      each m (by simp), Nat.succ_mul]
    omega

/-- One offset for each encoding. -/
private theorem length_offsets : (ms : List (List U256)) → (tail : Nat) →
    (Abi.offsets ms tail).length = ms.length
  | [], _ => rfl
  | _ :: ms, _ => by simp [Abi.offsets, length_offsets ms]

/-- The offset of an encoding counts the words of those before it. -/
private theorem getElem_offsets : (ms : List (List U256)) → (tail k : Nat) →
    (hk : k < (Abi.offsets ms tail).length) →
    (Abi.offsets ms tail)[k] = BitVec.ofNat 256 (32 * (tail + (ms.take k).flatten.length))
  | [], _, _, hk => absurd hk (by simp [Abi.offsets])
  | _ :: _, _, 0, _ => by simp [Abi.offsets]
  | m :: ms, tail, k + 1, hk => by
    simp only [Abi.offsets, List.getElem_cons_succ]
    rw [getElem_offsets ms (tail + m.length) k (by simpa [Abi.offsets] using hk)]
    simp [Nat.add_assoc]

/-- Static values take `a.size` words each. -/
private theorem length_static {a : Ty} (static : a.dynamic = false) (vs : List a.denote) :
    ∀ m ∈ vs.map a.abi, m.length = a.size := by
  intro m hm
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm
  rw [abi_of_static a x static, length_encode a x static]

mutual
/-- A static component is read from where its words are. -/
private theorem abiAt_static : (τ : Ty) → (v : τ.denote) → τ.dynamic = false →
    {limit : Nat} → {f : Nat → U256} → {base p : Nat} → Holds f p (τ.abi v) →
    τ.abiAt limit f base p = v
  | uint _, v, _, _, _, _, _, h | int _, v, _, _, _, _, _, h | address, v, _, _, _, _, _, h
  | bool, v, _, _, _, _, _, h | fixed _, v, _, _, _, _, _, h
  | wide _, v, _, _, _, _, _, h => decodeAt_encode _ v trivial h
  | tuple τs _, vs, static, limit, f, base, p, h => by
    have s : Values.dynamic τs = false := static
    rw [abi_of_static _ vs static] at h
    simp only [abiAt, s, Bool.false_eq_true, ↓reduceIte]
    exact Values.abiAt_static τs vs s h
  | sum τs _ _, v, static, limit, f, base, p, h => by
    have s : Values.dynamic τs = false := static
    rw [abi_of_static _ v static] at h
    have h' : Holds f p (Limbs.ofNat (tagWords τs.length) (Choice.index τs v)
        ++ Values.words τs (Choice.spread τs v)) := h
    have tag := toNat_of_holds _ _ p h'.left
    rw [Nat.mod_eq_of_lt (tag_lt (Choice.index_le τs v))] at tag
    have rest := Values.abiAt_static τs (Choice.spread τs v) s (limit := limit) (base := base)
      h'.right
    simp only [Limbs.length_ofNat] at rest
    simp only [abiAt, s, Bool.false_eq_true, ↓reduceIte, tag, rest, Choice.gather_spread]
  | vector a _ _, ⟨vs, len⟩, static, limit, f, base, p, h => by
    have s : a.dynamic = false := static
    subst len
    apply Subtype.ext
    simp only [abiAt, s, Bool.false_eq_true, ↓reduceIte]
    apply List.ext_getElem (by simp)
    intro k _ hk
    simp only [List.getElem_map, List.getElem_range]
    have hs : Holds f p (vs.map a.abi).flatten := by simpa [abi, Abi.sequence, s] using h
    have hk' : k < (vs.map a.abi).length := by simpa using hk
    have at_k := Holds.member _ hs k hk'
    rw [length_flatten_take _ (length_static s vs) k (Nat.le_of_lt hk'), List.getElem_map]
      at at_k
    exact abiAt_static a vs[k] s at_k
  | bytes, _, static, _, _, _, _, _ | string, _, static, _, _, _, _, _
  | array _, _, static, _, _, _, _, _ => by cases static
/-- Static values are read from where their words are. -/
private theorem _root_.Omegyu.Values.abiAt_static : (τs : List Ty) → (vs : Values τs) →
    Values.dynamic τs = false → {limit : Nat} → {f : Nat → U256} → {base p : Nat} →
    Holds f p (Values.words τs vs) → Values.abiAt τs limit f base p = vs
  | [], (), _, _, _, _, _, _ => rfl
  | τ :: τs, (x, xs), static, limit, f, base, p, h => by
    simp only [Values.dynamic, Bool.or_eq_false_iff] at static
    show (τ.abiAt limit f base p, Values.abiAt τs limit f base (p + τ.headSize)) = (x, xs)
    have first : Holds f p (τ.abi x) := by rw [abi_of_static τ x static.1]; exact h.left
    rw [abiAt_static τ x static.1 first,
      Values.abiAt_static τs xs static.2 (h.right.at (by
        rw [headSize_of_static τ x static.1, abi_of_static τ x static.1]))]
end

/-- A head has the same number of words whatever offset its tail starts at. -/
private theorem _root_.Omegyu.Values.length_heads : (τs : List Ty) → (vs : Values τs) →
    (tail : Nat) → (Values.heads τs vs tail).length = Values.headSize τs
  | [], _, _ => rfl
  | τ :: τs, (x, xs), tail => by
    by_cases d : τ.dynamic
    · simp [Values.heads, Values.headSize, Ty.headSize, d, Values.length_heads τs xs,
        Nat.add_comm]
    · have := headSize_of_static τ x (by simpa using d)
      simp [Values.heads, Values.headSize, d, Values.length_heads τs xs, this]

mutual
/-- A dynamic component is read from where its offset points, when the
offsets in its encoding are the numbers they stand for and its encoding
lies among the words read. -/
private theorem abiAt_dynamic : (τ : Ty) → (v : τ.denote) → τ.dynamic = true →
    τ.sized = true → {limit : Nat} → {f : Nat → U256} → {p : Nat} →
    32 * (τ.abi v).length < 2 ^ 256 → (τ.abi v).length ≤ limit → Holds f p (τ.abi v) →
    {base head : Nat} → base + (f head).toNat / 32 = p → τ.abiAt limit f base head = v
  | bytes, v, _, _, limit, f, p, small, within, h, base, head, loc
  | string, v, _, _, limit, f, p, small, within, h, base, head, loc => by
    simp only [abi, encode, List.length_cons, Bytes.length_pack] at small within h
    have fits : v.length < 2 ^ 256 := by omega
    have len : (f p).toNat = v.length := by
      rw [h.head, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    have le : v.length ≤ 32 * limit := by omega
    simp only [abiAt, Bytes.within, loc, len, le, ↓reduceIte]
    exact read_of_holds fits h
  | tuple τs _, vs, dyn, sized, limit, f, p, small, within, h, base, head, loc => by
    have d : Values.dynamic τs = true := dyn
    have shape : (tuple τs _).abi vs
        = Values.heads τs vs (Values.headSize τs) ++ Values.tails τs vs := rfl
    rw [shape] at small within h
    simp only [List.length_append, Values.length_heads] at small within
    simp only [abiAt, d, ↓reduceIte, loc]
    exact Values.abiAt_heads τs vs (Values.headSize τs) sized (base := p) (head := p) h.left
      (by simpa [Values.length_heads] using h.right) (by omega) (by omega)
  | sum τs ns l, v, dyn, sized, limit, f, p, small, within, h, base, head, loc => by
    -- The tuple of the tag and the alternatives, behind the offset.
    have d : Values.dynamic τs = true := dyn
    have shape : (sum τs ns l).abi v
        = Limbs.ofNat (tagWords τs.length) (Choice.index τs v)
          ++ (Values.heads τs (Choice.spread τs v) (tagWords τs.length + Values.headSize τs)
            ++ Values.tails τs (Choice.spread τs v)) := by
      simp only [abi, List.append_assoc]
    rw [shape] at small within h
    simp only [List.length_append, Limbs.length_ofNat, Values.length_heads] at small within
    have tag := toNat_of_holds _ _ p h.left
    rw [Nat.mod_eq_of_lt (tag_lt (Choice.index_le τs v))] at tag
    have rest := h.right
    simp only [Limbs.length_ofNat] at rest
    simp only [abiAt, d, ↓reduceIte, loc, tag]
    rw [Values.abiAt_heads τs (Choice.spread τs v) (tagWords τs.length + Values.headSize τs)
      sized (base := p) (head := p + tagWords τs.length) rest.left
      (rest.right.at (by simp only [Values.length_heads]; omega)) (by omega) (by omega)]
    exact Choice.gather_spread τs v
  | array a, v, _, sized, limit, f, p, small, within, h, base, head, loc => by
    simp only [Ty.sized, Bool.and_eq_true, decide_eq_true_eq] at sized
    have shape : (array a).abi v
        = BitVec.ofNat 256 v.length :: Abi.sequence a.dynamic (v.map a.abi) := rfl
    rw [shape] at small within h
    simp only [List.length_cons] at small within
    have count : v.length ≤ (Abi.sequence a.dynamic (v.map a.abi)).length := by
      cases ha : a.dynamic
      · have all := length_flatten_take _ (length_static ha v) _ (Nat.le_refl _)
        rw [List.take_of_length_le (Nat.le_refl _), List.length_map] at all
        simp only [Abi.sequence, Bool.false_eq_true, ↓reduceIte, all]
        exact Nat.le_mul_of_pos_right _ sized.2
      · simp only [Abi.sequence, ↓reduceIte, List.length_append, length_offsets,
          List.length_map]
        omega
    have len : (f p).toNat = v.length := by
      rw [h.head, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have le : v.length ≤ limit := by omega
    simp only [abiAt, loc, len, le, ↓reduceIte]
    apply List.ext_getElem (by simp)
    intro k _ hk
    simp only [List.getElem_map, List.getElem_range]
    have hk' : k < (v.map a.abi).length := by simpa using hk
    have hs := h.tail
    cases ha : a.dynamic
    · simp only [Abi.sequence, ha, Bool.false_eq_true, ↓reduceIte] at hs
      have at_k := Holds.member _ hs k hk'
      rw [length_flatten_take _ (length_static ha v) k (Nat.le_of_lt hk'), List.getElem_map]
        at at_k
      rw [show a.headSize = a.size by simp [headSize, ha]]
      exact abiAt_static a v[k] ha at_k
    · simp only [Abi.sequence, ha, ↓reduceIte] at hs small within
      simp only [List.length_append, length_offsets] at small within
      have word := hs.left k (by rw [length_offsets]; exact hk')
      rw [getElem_offsets] at word
      have below := length_member_le _ k hk'
      have off : (f (p + 1 + k)).toNat / 32
          = (v.map a.abi).length + ((v.map a.abi).take k).flatten.length :=
        offset_of word (by omega)
      have at_k := Holds.member _ hs.right k hk'
      rw [List.getElem_map] at at_k below
      rw [show a.headSize = 1 by simp [headSize, ha], Nat.mul_one]
      exact abiAt_dynamic a v[k] ha sized.1 (by omega) (by omega) at_k
        (by rw [off, length_offsets]; omega)
  | vector a _ pos, ⟨v, len⟩, dyn, sized, limit, f, p, small, within, h, base, head, loc => by
    -- The values are a tuple behind the offset: an offset for each, then
    -- each where its offset points.
    have ha : a.dynamic = true := dyn
    have sa : a.sized = true := sized
    subst len
    have shape : (vector a v.length pos).abi ⟨v, rfl⟩
        = Abi.offsets (v.map a.abi) (v.map a.abi).length ++ (v.map a.abi).flatten := by
      simp [abi, Abi.sequence, ha]
    rw [shape] at small within h
    simp only [List.length_append, length_offsets] at small within
    apply Subtype.ext
    simp only [abiAt, ha, ↓reduceIte, loc]
    apply List.ext_getElem (by simp)
    intro k _ hk
    simp only [List.getElem_map, List.getElem_range]
    have hk' : k < (v.map a.abi).length := by simpa using hk
    have word := h.left k (by rw [length_offsets]; exact hk')
    rw [getElem_offsets] at word
    have below := length_member_le _ k hk'
    have off : (f (p + k)).toNat / 32
        = (v.map a.abi).length + ((v.map a.abi).take k).flatten.length :=
      offset_of word (by omega)
    have at_k := Holds.member _ h.right k hk'
    rw [List.getElem_map] at at_k below
    exact abiAt_dynamic a v[k] ha sa (by omega) (by omega) at_k
      (by rw [off, length_offsets]; omega)
  | uint _, _, dyn, _, _, _, _, _, _, _, _, _, _ | int _, _, dyn, _, _, _, _, _, _, _, _, _, _
  | address, _, dyn, _, _, _, _, _, _, _, _, _, _ | bool, _, dyn, _, _, _, _, _, _, _, _, _, _
  | fixed _, _, dyn, _, _, _, _, _, _, _, _, _, _
  | wide _, _, dyn, _, _, _, _, _, _, _, _, _, _ => by cases dyn
/-- A tuple is read from its head and its tail, when the offsets in them
are the numbers they stand for and its tail lies among the words read. -/
private theorem _root_.Omegyu.Values.abiAt_heads : (τs : List Ty) → (vs : Values τs) →
    (tail : Nat) → Values.sized τs = true → {limit : Nat} → {f : Nat → U256} →
    {base head : Nat} → Holds f head (Values.heads τs vs tail) →
    Holds f (base + tail) (Values.tails τs vs) →
    32 * (tail + (Values.tails τs vs).length) < 2 ^ 256 →
    tail + (Values.tails τs vs).length ≤ limit → Values.abiAt τs limit f base head = vs
  | [], (), _, _, _, _, _, _, _, _, _, _ => rfl
  | τ :: τs, (x, xs), tail, sized, limit, f, base, head, hh, ht, small, within => by
    show (τ.abiAt limit f base head, Values.abiAt τs limit f base (head + τ.headSize)) = (x, xs)
    simp only [Values.sized, Bool.and_eq_true] at sized
    by_cases d : τ.dynamic
    · simp only [Values.heads, Values.tails, d, ↓reduceIte, List.length_append]
        at hh ht small within
      have off : (f head).toNat / 32 = tail := offset_of hh.head (by omega)
      have one : τ.headSize = 1 := by simp [Ty.headSize, d]
      rw [one,
        abiAt_dynamic τ x d sized.1 (p := base + tail) (by omega) (by omega) ht.left
          (by rw [off]),
        Values.abiAt_heads τs xs (tail + (τ.abi x).length) sized.2 (limit := limit)
          (base := base) hh.tail (ht.right.at (by omega)) (by omega) (by omega)]
    · have s : τ.dynamic = false := by simpa using d
      simp only [Values.heads, Values.tails, d, Bool.false_eq_true, ↓reduceIte]
        at hh ht small within
      rw [abiAt_static τ x s hh.left,
        Values.abiAt_heads τs xs tail sized.2 (head := head + τ.headSize)
          (hh.right.at (by rw [headSize_of_static τ x s])) ht small within]
end

end Ty

namespace Values

open Ty (Holds)

/-- Static values are encoded as their words in order. -/
theorem encode_of_static (τs : List Ty) (vs : Values τs) (static : dynamic τs = false) :
    encode τs vs = words τs vs := by
  have ⟨h, t⟩ := heads_of_static τs vs (headSize τs) static
  rw [encode, h, t, List.append_nil]

/-- Static values are read back from their words. -/
theorem ofWords_words (τs : List Ty) (vs : Values τs) (static : dynamic τs = false) :
    ofWords τs (words τs vs) = vs :=
  Values.abiAt_static τs vs static (by simpa using Ty.holds_getD (words τs vs) [])

/-- An encoding is read back as the values it encodes, whatever follows
it. -/
theorem decode_encode (τs : List Ty) (vs : Values τs) (rest : List U256)
    (sized : Values.sized τs = true) (small : 32 * (encode τs vs).length < 2 ^ 256) :
    decode τs (encode τs vs ++ rest) = some vs := by
  have hold := Ty.holds_getD (encode τs vs) rest
  have len : (encode τs vs).length = headSize τs + (tails τs vs).length := by
    simp [encode, length_heads]
  have read : ofWords τs (encode τs vs ++ rest) = vs :=
    abiAt_heads τs vs (headSize τs) sized (base := 0) hold.left
      (by simpa [length_heads] using hold.right) (by omega) (by simp; omega)
  simp [decode, read]

/-- Words are read as some values only when they start with the encoding
of those values. -/
theorem decode_sound {τs : List Ty} {ws : List U256} {vs : Values τs}
    (read : decode τs ws = some vs) : ∃ rest, ws = encode τs vs ++ rest := by
  simp only [decode] at read
  split at read
  · next start =>
    cases read
    exact ⟨_, (List.take_append_drop _ ws).symm.trans (by rw [start])⟩
  · cases read

/-- Values with the same encoding are the same values. -/
theorem encode_injective (τs : List Ty) {xs ys : Values τs} (sized : Values.sized τs = true)
    (small : 32 * (encode τs xs).length < 2 ^ 256) (same : encode τs xs = encode τs ys) :
    xs = ys := by
  have hx := decode_encode τs xs [] sized small
  rw [same, decode_encode τs ys [] sized (same ▸ small)] at hx
  exact (Option.some.inj hx).symm

end Values

namespace Args

/-- Evaluated arguments are the words of their values, in order. -/
theorem eval_eq_words {τs : List Ty} (xs : Args Ty.denote τs) (c : Context) :
    xs.eval c = (xs.values c).map (Values.words τs) := by
  induction τs with
  | nil => rfl
  | cons τ τs ih =>
    obtain ⟨x, xs⟩ := xs
    simp only [eval, values, ih]
    cases x.eval c <;> cases values xs c <;> rfl

/-- What an event, an error or a call carries is the encoding of its
arguments' values, whether or not they are static. -/
theorem encoded_eq_encode {τs : List Ty} (xs : Args Ty.denote τs) (c : Context) :
    xs.encoded c = (xs.values c).map (Values.encode τs) := by
  unfold encoded
  split
  · rfl
  · next dyn =>
    rw [eval_eq_words]
    congr 1
    funext vs
    exact (Values.encode_of_static τs vs (by simpa using dyn)).symm

end Args
end Omegyu
