import Omegyu.Logic.Bytes

/-!
# Words hold values

A value's words hold all of it: reading the words of a value, wherever
they are, gives the value back, so distinct values have distinct words.
Storage reads and mapping keys rest on this.

A byte string's first word is its length, so the laws ask that the length
fit a word (`Ty.Fits`), which no byte string an EVM can hold fails.  A
static value always fits.  A wide integer's limbs are read back as the
number they were written from (`toNat_of_holds`).

Changes to the definitions that these proofs reject, each made and undone
on 2026-12-12:

| Change | Rejected by |
|---|---|
| `Limbs.ofNat` gives the least significant limb first | `toNat_of_holds`, so `decodeAt_encode` |
| `Ty.decodeAt` reads one limb fewer of a wide integer | `decodeAt_encode` |
| `Ty.spanAt` counts one limb fewer of a wide integer | `spanAt_encode` |
| `Ty.size` counts one limb fewer of a wide integer | `length_encode` |
| `Ty.decodeAt` reads a signed integer's bits one place up | `decodeAt_encode` |
| `Ty.encode` extends a signed integer with zeros | `encode_int` |

Made and undone on 2026-12-13, for tuples and fixed arrays:

| Change | Rejected by |
|---|---|
| `Ty.spanAt` counts one value fewer of a fixed array | `spanAt_encode` |
| `Values.decodeAt` reads a tuple's next member one word on | `decodeAt_encode` |
| `Ty.size` counts one value more of a fixed array | `length_encode` |
| `Ty.dynamic` calls every fixed array static | `fits_of_static`, `length_encode` |

Made and undone on 2026-12-13, for sums:

| Change | Rejected by |
|---|---|
| `Choice.index` gives the first alternative the index 1 | `gather_spread`, so `decodeAt_encode` |
| `Choice.spread` puts the zero where the value held is | `gather_spread`, so `decodeAt_encode` |
| `Ty.spanAt` of a sum leaves out its tag | `spanAt_encode` |
| `Ty.tagWords` is one word whatever the number of alternatives | `tag_lt`, so `decodeAt_encode` |

A sum's words hold its tag, the index of its alternative, in as many words
as the index needs (`Ty.tagWords`, one below `2 ^ 256` alternatives): with
one word, two values of a sum of more alternatives would have the same
words.  A nested inductive cannot bound its list by a proof, so the bound is
in the words, not the type.
-/

namespace Omegyu

namespace Choice

/-- A value's index is below the number of alternatives, or 0. -/
theorem index_le : (τs : List Ty) → (v : Choice τs) → index τs v ≤ τs.length
  | [], _ | [_], _ => by simp [index]
  | _ :: _ :: _, .inl _ => by simp [index]
  | _ :: σ :: τs, .inr x => by
    have := index_le (σ :: τs) x
    simp only [index, List.length_cons] at this ⊢
    omega

/-- The value at its index among the values its words spread it to is the
value. -/
@[simp] theorem gather_spread : (τs : List Ty) → (v : Choice τs) →
    gather τs (index τs v) (spread τs v) = v
  | [], () | [_], _ | _ :: _ :: _, .inl _ => rfl
  | _ :: σ :: τs, .inr x => by simp only [index, spread, gather, gather_spread (σ :: τs) x]

end Choice

namespace Ty

/-- The tag words of a sum hold the index of any of its alternatives. -/
theorem tag_lt {count index : Nat} (le : index ≤ count) :
    index < 2 ^ (256 * tagWords count) := by
  have below := Nat.lt_mul_div_succ count (b := 2 ^ 256) (by decide)
  have grows : count / 2 ^ 256 + 1 ≤ 2 ^ (256 * (count / 2 ^ 256)) :=
    Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  have : 2 ^ 256 * (count / 2 ^ 256 + 1) ≤ 2 ^ (256 * tagWords count) := by
    rw [tagWords, show 256 * (count / 2 ^ 256 + 1) = 256 * (count / 2 ^ 256) + 256 by omega,
      Nat.pow_add, Nat.mul_comm (2 ^ (256 * _))]
    exact Nat.mul_le_mul_left _ grows
  omega

mutual
/-- The lengths of a value's byte strings and arrays fit a word. -/
def Fits : (τ : Ty) → τ.denote → Prop
  | tuple τs _, vs => Values.Fits τs vs
  | sum τs _ _, v => Values.Fits τs (Choice.spread τs v)
  | bytes, v => v.length < 2 ^ 256
  | string, v => v.length < 2 ^ 256
  | array a, vs => vs.length < 2 ^ 256 ∧ ∀ v ∈ vs, a.Fits v
  | vector a _ _, vs => ∀ v ∈ vs.1, a.Fits v
  | _, _ => True
/-- Each of some values fits. -/
def _root_.Omegyu.Values.Fits : (τs : List Ty) → Values τs → Prop
  | [], _ => True
  | τ :: τs, (x, xs) => τ.Fits x ∧ Values.Fits τs xs
end

mutual
/-- A static value fits. -/
theorem fits_of_static : (τ : Ty) → (v : τ.denote) → τ.dynamic = false → τ.Fits v
  | uint _, _, _ | int _, _, _ | address, _, _ | bool, _, _ | fixed _, _, _
  | wide _, _, _ => trivial
  | tuple τs _, vs, static => Values.fits_of_static τs vs static
  | sum τs _ _, v, static => Values.fits_of_static τs (Choice.spread τs v) static
  | vector a _ _, _, static => fun v _ => fits_of_static a v static
  | bytes, _, static | string, _, static | array _, _, static => by cases static
theorem _root_.Omegyu.Values.fits_of_static : (τs : List Ty) → (vs : Values τs) →
    Values.dynamic τs = false → Values.Fits τs vs
  | [], _, _ => trivial
  | τ :: τs, (x, xs), static => by
    simp only [Values.dynamic, Bool.or_eq_false_iff] at static
    exact ⟨fits_of_static τ x static.1, Values.fits_of_static τs xs static.2⟩
end

@[simp] theorem fits_uint (n : Fin 257) (v : BitVec n.val) : (uint n).Fits v := trivial
@[simp] theorem fits_int (n : Fin 257) (v : BitVec n.val) : (int n).Fits v := trivial

/-- A signed integer's word is its integer modulo `2 ^ 256`, as the ABI
has it: the value sign-extended. -/
theorem encode_int (n : Fin 257) (v : BitVec n.val) :
    (int n).encode v = [BitVec.ofInt 256 v.toInt] := by
  show [v.signExtend 256] = _
  rw [← BitVec.toInt_signExtend_of_le (v := 256) (Nat.le_of_lt_succ n.isLt), BitVec.ofInt_toInt]
@[simp] theorem fits_address (v : Address) : address.Fits v := trivial
@[simp] theorem fits_bool (v : Bool) : bool.Fits v := trivial
@[simp] theorem fits_fixed (n : Fin 33) (v : BitVec (8 * n.val)) : (fixed n).Fits v := trivial
@[simp] theorem fits_unit (v : Unit) : unit.Fits v := trivial
@[simp] theorem fits_wide (k : Nat) (v : BitVec (256 * (k + 2))) : (wide k).Fits v := trivial

/-- The words from an index are the given ones. -/
def Holds (f : Nat → U256) (i : Nat) (ws : List U256) : Prop :=
  ∀ k (h : k < ws.length), f (i + k) = ws[k]

theorem Holds.left {f : Nat → U256} {i : Nat} {xs ys : List U256} (h : Holds f i (xs ++ ys)) :
    Holds f i xs := by
  intro k hk
  have := h k (by simp; omega)
  simpa [List.getElem_append_left hk] using this

theorem Holds.right {f : Nat → U256} {i : Nat} {xs ys : List U256} (h : Holds f i (xs ++ ys)) :
    Holds f (i + xs.length) ys := by
  intro k hk
  have := h (xs.length + k) (by simp; omega)
  simpa [Nat.add_assoc] using this

theorem Holds.head {f : Nat → U256} {i : Nat} {w : U256} {ws : List U256}
    (h : Holds f i (w :: ws)) : f i = w :=
  h 0 (Nat.zero_lt_succ _)

theorem Holds.tail {f : Nat → U256} {i : Nat} {w : U256} {ws : List U256}
    (h : Holds f i (w :: ws)) : Holds f (i + 1) ws := by
  intro k hk
  have := h (k + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- A list holds itself from index 0, whatever follows it. -/
theorem holds_getD (ws rest : List U256) : Holds (fun i => (ws ++ rest).getD i 0) 0 ws := by
  intro k hk
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, hk]

/-- A byte string is read back from where its words are. -/
theorem read_of_holds {f : Nat → U256} {i : Nat} {v : List UInt8} (fits : v.length < 2 ^ 256)
    (h : Holds f i (BitVec.ofNat 256 v.length :: Bytes.pack v)) : Bytes.read f i = v := by
  have len : (f i).toNat = v.length := by
    rw [h.head]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have words : (List.range ((v.length + 31) / 32)).map (fun k => f (i + 1 + k)) = Bytes.pack v := by
    apply List.ext_getElem
    · simp
    · intro k h₁ h₂
      simp only [List.getElem_map, List.getElem_range]
      exact h.tail k h₂
  simp only [Bytes.read, len, words]
  exact Bytes.take_unpack_pack v

/-- Limbs read where they are make the number they were written from,
modulo their width. -/
theorem toNat_of_holds {f : Nat → U256} : (count n i : Nat) →
    Holds f i (Limbs.ofNat count n) → Limbs.toNat count f i = n % 2 ^ (256 * count)
  | 0, n, _, _ => (Nat.mod_one n).symm
  | count + 1, n, i, h => by
    have rest := toNat_of_holds count n (i + 1) h.tail
    simp only [Limbs.toNat, h.head, BitVec.toNat_ofNat, rest]
    rw [Nat.mul_succ, Nat.pow_add, Nat.mod_mul (a := 2 ^ (256 * count))]
    have := Nat.mul_comm (n / 2 ^ (256 * count) % 2 ^ 256) (2 ^ (256 * count))
    omega

/-- Values in a row, each spanned where its words are, span their words. -/
theorem spanMany_flatMap {α : Type} (enc : α → List U256) (span : Nat → Nat)
    {f : Nat → U256} : (vs : List α) → (i : Nat) →
    (∀ v ∈ vs, ∀ j, Holds f j (enc v) → span j = (enc v).length) →
    Holds f i (vs.flatMap enc) → spanMany span vs.length i = (vs.flatMap enc).length
  | [], _, _, _ => rfl
  | v :: vs, i, each, h => by
    have h' : Holds f i (enc v ++ vs.flatMap enc) := by simpa [List.flatMap_cons] using h
    have s := each v (by simp) i h'.left
    have rest := spanMany_flatMap enc span vs (i + (enc v).length)
      (fun w hw => each w (by simp [hw])) h'.right
    simp [spanMany, s, rest, List.flatMap_cons]

/-- Values in a row, each read where its words are, are read back. -/
theorem readMany_flatMap {α : Type} (enc : α → List U256) (span : Nat → Nat) (read : Nat → α)
    {f : Nat → U256} : (vs : List α) → (i : Nat) →
    (∀ v ∈ vs, ∀ j, Holds f j (enc v) → span j = (enc v).length ∧ read j = v) →
    Holds f i (vs.flatMap enc) → readMany span read vs.length i = vs
  | [], _, _, _ => rfl
  | v :: vs, i, each, h => by
    have h' : Holds f i (enc v ++ vs.flatMap enc) := by simpa [List.flatMap_cons] using h
    have here := each v (by simp) i h'.left
    have rest := readMany_flatMap enc span read vs (i + (enc v).length)
      (fun w hw => each w (by simp [hw])) h'.right
    simp [readMany, here.1, here.2, rest]

/-- The length word of an array's words is its length. -/
private theorem length_of_holds {α : Type} {f : Nat → U256} {i : Nat} {vs : List α}
    {ws : List U256} (fits : vs.length < 2 ^ 256)
    (h : Holds f i (BitVec.ofNat 256 vs.length :: ws)) : (f i).toNat = vs.length := by
  rw [h.head]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

mutual
/-- The words of a value read where they are give the number of words. -/
theorem spanAt_encode : (τ : Ty) → (v : τ.denote) → τ.Fits v → {f : Nat → U256} → {i : Nat} →
    Holds f i (τ.encode v) → τ.spanAt f i = (τ.encode v).length
  | uint _, _, _, _, _, _ | int _, _, _, _, _, _ | address, _, _, _, _, _
  | bool, _, _, _, _, _ | fixed _, _, _, _, _, _ => rfl
  | wide k, _, _, _, _, _ => by simp [spanAt, encode]
  | tuple τs _, vs, fits, _, _, h => Values.spanAt_words τs vs fits h
  | sum τs _ _, v, fits, f, i, h => by
    have h' : Holds f i (Limbs.ofNat (tagWords τs.length) (Choice.index τs v)
        ++ Values.words τs (Choice.spread τs v)) := h
    have rest := Values.spanAt_words τs (Choice.spread τs v) fits h'.right
    simp only [Limbs.length_ofNat] at rest
    simp [spanAt, encode, rest]
  | vector a _ _, ⟨vs, len⟩, fits, f, i, h => by
    subst len
    exact spanMany_flatMap a.encode (a.spanAt f) vs i
      (fun v hv _ hj => spanAt_encode a v (fits v hv) hj) h
  | bytes, v, fits, f, i, h | string, v, fits, f, i, h => by
    have fits' : v.length < 2 ^ 256 := fits
    have len : (f i).toNat = v.length := by
      rw [h.head]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits']
    simp [spanAt, encode, len, Nat.add_comm]
  | array a, vs, fits, f, i, h => by
    have many := spanMany_flatMap a.encode (a.spanAt f) vs (i + 1)
      (fun v hv _ hj => spanAt_encode a v (fits.2 v hv) hj) h.tail
    simp [spanAt, encode, length_of_holds fits.1 h, many, Nat.add_comm]
/-- Values in a row, read where their words are, give the number of words. -/
theorem _root_.Omegyu.Values.spanAt_words : (τs : List Ty) → (vs : Values τs) →
    Values.Fits τs vs → {f : Nat → U256} → {i : Nat} → Holds f i (Values.words τs vs) →
    Values.spanAt τs f i = (Values.words τs vs).length
  | [], _, _, _, _, _ => rfl
  | τ :: τs, (x, xs), fits, f, i, h => by
    have ha := spanAt_encode τ x fits.1 (f := f) (i := i) h.left
    have hb := Values.spanAt_words τs xs fits.2 (f := f) (i := i + (τ.encode x).length) h.right
    simp [Values.spanAt, Values.words, ha, hb]
end

mutual
/-- The words of a value read where they are give the value. -/
theorem decodeAt_encode : (τ : Ty) → (v : τ.denote) → τ.Fits v → {f : Nat → U256} → {i : Nat} →
    Holds f i (τ.encode v) → τ.decodeAt f i = v
  | uint n, v, _, f, i, h => by
    have := n.isLt
    simp only [decodeAt, h.head]
    ext j hj
    have hlt : j < 256 := by omega
    simp [hlt, BitVec.getLsbD_eq_getElem hj]
  | int n, v, _, f, i, h => by
    -- The low bits of the sign extension are the value's.
    have := n.isLt
    simp only [decodeAt, h.head]
    ext j hj
    have hlt : j < 256 := by omega
    simp only [BitVec.getElem_setWidth]
    rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_signExtend]
    simp [hj]
  | wide k, v, _, f, i, h => by
    simp only [decodeAt, encode] at h ⊢
    rw [toNat_of_holds (k + 2) v.toNat i h, Nat.mod_eq_of_lt v.isLt]
    exact BitVec.ofNat_toNat _ v |>.trans (BitVec.setWidth_eq v)
  | address, v, _, f, i, h => by
    simp only [decodeAt, h.head]
    apply BitVec.eq_of_toNat_eq
    simp
  | bool, v, _, f, i, h => by
    simp only [decodeAt, h.head]
    cases v <;> simp
  | fixed n, v, _, f, i, h => by
    have := n.isLt
    simp only [decodeAt, h.head]
    ext j hj
    have h1 : 256 - 8 * n.val + j < 256 := by omega
    have h2 : ¬ (256 - 8 * n.val + j < 256 - 8 * n.val) := by omega
    have h3 : j < 256 := by omega
    simp [h1, h2, h3, BitVec.getLsbD_eq_getElem hj]
  | tuple τs _, vs, fits, _, _, h => Values.decodeAt_words τs vs fits h
  | sum τs _ _, v, fits, f, i, h => by
    have h' : Holds f i (Limbs.ofNat (tagWords τs.length) (Choice.index τs v)
        ++ Values.words τs (Choice.spread τs v)) := h
    have tag := toNat_of_holds _ _ i h'.left
    rw [Nat.mod_eq_of_lt (tag_lt (Choice.index_le τs v))] at tag
    have rest := Values.decodeAt_words τs (Choice.spread τs v) fits h'.right
    simp only [Limbs.length_ofNat] at rest
    simp only [decodeAt, tag, rest, Choice.gather_spread]
  | vector a _ _, ⟨vs, len⟩, fits, f, i, h => by
    subst len
    exact Subtype.ext (readMany_flatMap a.encode (a.spanAt f) (a.decodeAt f) vs i
      (fun v hv _ hj => ⟨spanAt_encode a v (fits v hv) hj, decodeAt_encode a v (fits v hv) hj⟩)
      h)
  | bytes, v, fits, f, i, h | string, v, fits, f, i, h => read_of_holds fits h
  | array a, vs, fits, f, i, h => by
    have many := readMany_flatMap a.encode (a.spanAt f) (a.decodeAt f) vs (i + 1)
      (fun v hv _ hj =>
        ⟨spanAt_encode a v (fits.2 v hv) hj, decodeAt_encode a v (fits.2 v hv) hj⟩)
      h.tail
    simp [decodeAt, length_of_holds fits.1 h, many]
/-- Values in a row, read where their words are, are read back. -/
theorem _root_.Omegyu.Values.decodeAt_words : (τs : List Ty) → (vs : Values τs) →
    Values.Fits τs vs → {f : Nat → U256} → {i : Nat} → Holds f i (Values.words τs vs) →
    Values.decodeAt τs f i = vs
  | [], (), _, _, _, _ => rfl
  | τ :: τs, (x, xs), fits, f, i, h => by
    have ha := decodeAt_encode τ x fits.1 (f := f) (i := i) h.left
    have sa := spanAt_encode τ x fits.1 (f := f) (i := i) h.left
    have hb := Values.decodeAt_words τs xs fits.2 (f := f) (i := i + (τ.encode x).length) h.right
    simp [Values.decodeAt, ha, sa, hb]
end

/-- Values of `s` words each take `s` words apiece. -/
private theorem length_flatMap_of {α : Type} (enc : α → List U256) (s : Nat) :
    (vs : List α) → (∀ v ∈ vs, (enc v).length = s) → (vs.flatMap enc).length = vs.length * s
  | [], _ => by simp
  | v :: vs, each => by
    have rest := length_flatMap_of enc s vs fun w hw => each w (by simp [hw])
    simp [List.flatMap_cons, each v (by simp), rest, Nat.succ_mul, Nat.add_comm]

mutual
/-- A static value has as many words as its type. -/
@[simp] theorem length_encode : (τ : Ty) → (v : τ.denote) → τ.dynamic = false →
    (τ.encode v).length = τ.size
  | uint _, _, _ | int _, _, _ | address, _, _ | bool, _, _ | fixed _, _, _ => rfl
  | wide k, _, _ => by simp [encode, size]
  | tuple τs _, vs, static => Values.length_words τs vs static
  | sum τs _ _, v, static => by
    simp [encode, size, Values.length_words τs (Choice.spread τs v) static]
  | vector a _ _, ⟨vs, len⟩, static => by
    subst len
    exact length_flatMap_of a.encode a.size vs fun v _ => length_encode a v static
  | bytes, _, static | string, _, static | array _, _, static => by cases static
/-- Static values have as many words as their types. -/
theorem _root_.Omegyu.Values.length_words : (τs : List Ty) → (vs : Values τs) →
    Values.dynamic τs = false → (Values.words τs vs).length = Values.size τs
  | [], _, _ => rfl
  | τ :: τs, (x, xs), static => by
    simp only [Values.dynamic, Bool.or_eq_false_iff] at static
    simp [Values.words, Values.size, length_encode τ x static.1,
      Values.length_words τs xs static.2]
end

/-- The words of a value, with anything after them, hold the value. -/
theorem decode_append (τ : Ty) (v : τ.denote) (fits : τ.Fits v) (rest : List U256) :
    τ.decode (τ.encode v ++ rest) = v :=
  decodeAt_encode τ v fits (holds_getD _ rest)

@[simp] theorem decode_encode (τ : Ty) (v : τ.denote) (fits : τ.Fits v) :
    τ.decode (τ.encode v) = v := by
  simpa using decode_append τ v fits []

theorem encode_injective (τ : Ty) {x y : τ.denote} (fx : τ.Fits x) (fy : τ.Fits y)
    (h : τ.encode x = τ.encode y) : x = y := by
  rw [← decode_encode τ x fx, ← decode_encode τ y fy, h]

@[simp] theorem encode_inj (τ : Ty) {x y : τ.denote} (fx : τ.Fits x) (fy : τ.Fits y) :
    τ.encode x = τ.encode y ↔ x = y :=
  ⟨encode_injective τ fx fy, fun h => h ▸ rfl⟩

end Ty
end Omegyu
