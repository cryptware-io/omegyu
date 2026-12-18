import Omegyu.Compile.Law.Codec.Lay
import Omegyu.Compile.Law.Codec.Laid

/-!
# The words of an encoding, counted as `Lay` counts them

The lengths of `Ty.abi` of each dynamic type as `tailWords`, `tailsAll` and
`tailsOf` count them (`length_abi_tuple`, `length_abi_array`, …), and the
predicates `Lay` is proved against: `Capped limit τ x`, every array in `x`
of values of no words has at most `limit` of them, as `Ty.abiAt` reads
them; `Enc W stop limit a τ x`, the words `W` reads from `a` are the
encoding of `x`, below `stop`, and `x` is capped.
-/

namespace Omegyu.Compile.Codec

theorem headSize_cons (τ : Ty) (τs : List Ty) :
    Values.headSize (τ :: τs) = τ.headSize + Values.headSize τs := by
  simp only [Values.headSize, List.map_cons, List.sum_cons]

mutual
/-- Every array in a value of values of no words has at most `limit`. -/
def Capped (limit : Nat) : (τ : Ty) → τ.denote → Prop
  | .tuple τs _, vs => CappedAll limit τs vs
  | .vector a _ _, vs => ∀ x ∈ vs.1, Capped limit a x
  | .array a, vs => (a.size = 0 → vs.length ≤ limit) ∧ ∀ x ∈ vs, Capped limit a x
  | .sum τs _ _, v => CappedAll limit τs (Choice.spread τs v)
  | .bytes, _ | .string, _ | .uint _, _ | .int _, _ | .wide _, _ | .address, _ | .bool, _
  | .fixed _, _ => True
/-- `Capped` of each of some values. -/
def CappedAll (limit : Nat) : (τs : List Ty) → Values τs → Prop
  | [], _ => True
  | τ :: τs, (x, xs) => Capped limit τ x ∧ CappedAll limit τs xs
end

/-- The words from `a` are the encoding of `x`, below `stop`, and `x` is
capped. -/
def Enc (W : Nat → U256) (stop limit a : Nat) (τ : Ty) (x : τ.denote) : Prop :=
  wordsFrom W a (τ.abi x).length = τ.abi x ∧ a + 32 * (τ.abi x).length ≤ stop ∧
    Capped limit τ x

mutual
/-- A static value has no arrays. -/
theorem capped_of_static (limit : Nat) : (τ : Ty) → (x : τ.denote) → τ.dynamic = false →
    Capped limit τ x
  | .uint _, _, _ | .int _, _, _ | .wide _, _, _ | .address, _, _ | .bool, _, _
  | .fixed _, _, _ => trivial
  | .tuple τs _, xs, static => cappedAll_of_static limit τs xs static
  | .sum τs _ _, v, static => cappedAll_of_static limit τs (Choice.spread τs v) static
  | .vector a _ _, _, static => fun x _ => capped_of_static limit a x static
  | .bytes, _, static | .string, _, static | .array _, _, static => by cases static
/-- `capped_of_static` of each of some values. -/
theorem cappedAll_of_static (limit : Nat) : (τs : List Ty) → (xs : Values τs) →
    Values.dynamic τs = false → CappedAll limit τs xs
  | [], _, _ => trivial
  | τ :: τs, (x, xs), static => by
    simp only [Values.dynamic, Bool.or_eq_false_iff] at static
    exact ⟨capped_of_static limit τ x static.1, cappedAll_of_static limit τs xs static.2⟩
end

mutual
/-- A value capped by a limit is capped by a greater one. -/
theorem Capped.mono {limit limit' : Nat} (le : limit ≤ limit') : (τ : Ty) → (x : τ.denote) →
    Capped limit τ x → Capped limit' τ x
  | .tuple τs _, xs, capped => CappedAll.mono le τs xs capped
  | .sum τs _ _, v, capped => CappedAll.mono le τs (Choice.spread τs v) capped
  | .vector a _ _, _, capped => fun x mem => Capped.mono le a x (capped x mem)
  | .array a, _, ⟨count, each⟩ =>
    ⟨fun zero => Nat.le_trans (count zero) le, fun x mem => Capped.mono le a x (each x mem)⟩
  | .uint _, _, _ | .int _, _, _ | .wide _, _, _ | .address, _, _ | .bool, _, _
  | .fixed _, _, _ | .bytes, _, _ | .string, _, _ => trivial
/-- `Capped.mono` of each of some values. -/
theorem CappedAll.mono {limit limit' : Nat} (le : limit ≤ limit') : (τs : List Ty) →
    (xs : Values τs) → CappedAll limit τs xs → CappedAll limit' τs xs
  | [], _, _ => trivial
  | τ :: τs, (x, xs), ⟨first, rest⟩ => ⟨Capped.mono le τ x first, CappedAll.mono le τs xs rest⟩
end

/-- A dynamic component takes its encoding's words in the tail. -/
theorem tailWords_dynamic {τ : Ty} (dyn : τ.dynamic = true) (x : τ.denote) :
    tailWords τ x = (τ.abi x).length := by
  simp [tailWords, dyn]

/-- The tail of a tuple has the tail words of its components. -/
theorem length_tails : (τs : List Ty) → (xs : Values τs) →
    (Values.tails τs xs).length = tailsAll τs xs
  | [], _ => rfl
  | τ :: τs, (x, xs) => by
    cases dyn : τ.dynamic
    · simp [Values.tails, tailsAll, tailWords, dyn, length_tails τs xs]
    · simp [Values.tails, tailsAll, tailWords, dyn, length_tails τs xs]

/-- The tail words before value `i` of an array of dynamic values. -/
theorem tailsBefore_dynamic {a : Ty} (dyn : a.dynamic = true) (xs : List a.denote) (i : Nat) :
    tailsBefore a xs i = ((xs.map a.abi).take i).flatten.length := by
  have each : (xs.take i).map (tailWords a) = (xs.take i).map (fun x => (a.abi x).length) :=
    List.map_congr_left fun x _ => tailWords_dynamic dyn x
  simp only [tailsBefore, each, List.length_flatten, List.map_take, List.map_map]
  rfl

/-- The tail words of the values of an array of dynamic values. -/
theorem tailsOf_dynamic {a : Ty} (dyn : a.dynamic = true) (xs : List a.denote) :
    tailsOf a xs = (xs.map a.abi).flatten.length := by
  have each : xs.map (tailWords a) = xs.map (fun x => (a.abi x).length) :=
    List.map_congr_left fun x _ => tailWords_dynamic dyn x
  simp only [tailsOf, each, List.length_flatten, List.map_map]
  rfl

theorem tailsBefore_zero (a : Ty) (xs : List a.denote) : tailsBefore a xs 0 = 0 := by
  simp [tailsBefore]

/-- The tail words before value `i + 1` are those before value `i` and its
own. -/
theorem tailsBefore_succ (a : Ty) (xs : List a.denote) (i : Nat) (lt : i < xs.length) :
    tailsBefore a xs (i + 1) = tailsBefore a xs i + tailWords a xs[i] := by
  rw [tailsBefore, tailsBefore, List.take_add_one, List.getElem?_eq_getElem lt]
  simp only [Option.toList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

/-- The tail words before every value are those of all. -/
theorem tailsBefore_length (a : Ty) (xs : List a.denote) :
    tailsBefore a xs xs.length = tailsOf a xs := by
  simp [tailsBefore, tailsOf]

theorem tailsBefore_cons (a : Ty) (x : a.denote) (xs : List a.denote) (i : Nat) :
    tailsBefore a (x :: xs) (i + 1) = tailWords a x + tailsBefore a xs i := by
  simp [tailsBefore]

theorem tailsOf_cons (a : Ty) (x : a.denote) (xs : List a.denote) :
    tailsOf a (x :: xs) = tailWords a x + tailsOf a xs := by
  simp [tailsOf]

/-- A byte string's encoding: its length word, then its bytes in words. -/
theorem length_abi_bytes (x : List UInt8) : (Ty.bytes.abi x).length = chunks x.length + 1 := by
  simp [Ty.abi, Ty.encode, Bytes.length_pack, chunks]

theorem length_abi_string (x : List UInt8) :
    (Ty.string.abi x).length = chunks x.length + 1 := by
  simp [Ty.abi, Ty.encode, Bytes.length_pack, chunks]

/-- A dynamic tuple's encoding: its head, then its components' tails. -/
theorem length_abi_tuple (τs : List Ty) (ns : List String) (xs : Values τs) :
    ((Ty.tuple τs ns).abi xs).length = Values.headSize τs + tailsAll τs xs := by
  simp [Ty.abi, length_heads, length_tails]

/-- The offsets of encodings, one each. -/
theorem length_offsets : (ms : List (List U256)) → (tail : Nat) →
    (Abi.offsets ms tail).length = ms.length
  | [], _ => rfl
  | _ :: ms, _ => by simp [Abi.offsets, length_offsets ms]

/-- Static values take `a.size` words each. -/
theorem length_flatten_static {a : Ty} (static : a.dynamic = false) (xs : List a.denote) :
    (xs.map a.abi).flatten.length = xs.length * a.size := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_cons,
      Ty.abi_of_static a x static, Ty.length_encode a x static, Nat.succ_mul]
    omega

/-- An array's encoding: its count, then its values as a tuple. -/
theorem length_abi_array (a : Ty) (xs : List a.denote) :
    ((Ty.array a).abi xs).length =
      1 + (if a.dynamic then xs.length + tailsOf a xs else xs.length * a.size) := by
  cases dyn : a.dynamic
  · simp [Ty.abi, Abi.sequence, dyn, length_flatten_static dyn]
    omega
  · simp [Ty.abi, Abi.sequence, dyn, length_offsets, tailsOf_dynamic dyn]
    omega

/-- A dynamic fixed array's encoding: an offset for each value, then the
values. -/
theorem length_abi_vector (a : Ty) (n : Nat) (p : 0 < n) (dyn : a.dynamic = true)
    (xs : (Ty.vector a n p).denote) :
    ((Ty.vector a n p).abi xs).length = n + tailsOf a xs.1 := by
  simp [Ty.abi, Abi.sequence, dyn, length_offsets, tailsOf_dynamic dyn, xs.2]

/-- A sum of one tag word: its tag, then its alternatives as a tuple. -/
theorem tagWords_one {n : Nat} (lt : n < 2 ^ 256) : Ty.tagWords n = 1 := by
  simp [Ty.tagWords, Nat.div_eq_of_lt lt]

/-- A dynamic sum's encoding: its tag, the head of its alternatives, then
their tails. -/
theorem length_abi_sum (τs : List Ty) (ns : List String) (l : String)
    (lt : τs.length < 2 ^ 256)
    (v : (Ty.sum τs ns l).denote) :
    ((Ty.sum τs ns l).abi v).length =
      1 + Values.headSize τs + tailsAll τs (Choice.spread τs v) := by
  simp [Ty.abi, length_heads, length_tails, tagWords_one lt, Limbs.length_ofNat]
  omega

end Omegyu.Compile.Codec
