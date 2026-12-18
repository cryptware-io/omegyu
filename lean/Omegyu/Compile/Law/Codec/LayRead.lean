import Omegyu.Compile.Law.Codec.LayAbi
import Omegyu.Compile.Law.Codec.LayReadAt

/-!
# What `Values.read` reads, laid out

`read_lay`: `Values.read` reads values of types the codec takes from a
payload at any base exactly when the buffer holds them as `LayAll`
says, with `limit` the words of the data, for every list of types:
`Ty.sized` is not needed.  Two steps: `read_capped`, the data holds their
encoding and their arrays are capped, since `Ty.abiAt` reads values of no
words only up to the words read (`cappedAll_abiAt`) and reads back capped
values (`readAllAt_heads`), then `layAll_iff`.

Mutations of an isolated `Values.read` with the same proofs. Counting
words from the entire byte array or reading from one word past the
payload breaks `read_capped`, the premise of both relocation laws.
-/

namespace Omegyu.Compile.Codec

theorem spread_zero : (τs : List Ty) → Choice.spread τs (Choice.zero τs) = Values.zero τs
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

mutual
/-- A zero has no values in its arrays. -/
theorem capped_zero (limit : Nat) : (τ : Ty) → Capped limit τ τ.zero
  | .tuple τs _ => cappedAll_zero limit τs
  | .sum τs _ _ => by
    show CappedAll limit τs (Choice.spread τs (Choice.zero τs))
    rw [spread_zero]
    exact cappedAll_zero limit τs
  | .vector a n _ => fun x mem => by
    rw [List.eq_of_mem_replicate mem]
    exact capped_zero limit a
  | .array _ => ⟨fun _ => Nat.zero_le _, fun _ mem => by cases mem⟩
  | .uint _ | .int _ | .wide _ | .address | .bool | .fixed _ | .bytes | .string => trivial
/-- `capped_zero` of some types. -/
theorem cappedAll_zero (limit : Nat) : (τs : List Ty) → CappedAll limit τs (Values.zero τs)
  | [] => trivial
  | τ :: τs => ⟨capped_zero limit τ, cappedAll_zero limit τs⟩
end

/-- The values a sum's words spread its value to are capped when those it
was gathered from are. -/
theorem cappedAll_spread_gather (limit : Nat) : (τs : List Ty) → (i : Nat) →
    (vs : Values τs) → CappedAll limit τs vs →
    CappedAll limit τs (Choice.spread τs (Choice.gather τs i vs))
  | [], _, _, _ => trivial
  | [_], _, (_, ()), ⟨first, _⟩ => ⟨first, trivial⟩
  | _ :: σ :: τs, 0, (_, _), ⟨first, _⟩ => ⟨first, cappedAll_zero limit (σ :: τs)⟩
  | τ :: σ :: τs, i + 1, (_, xs), ⟨_, rest⟩ =>
    ⟨capped_zero limit τ, cappedAll_spread_gather limit (σ :: τs) i xs rest⟩

mutual
/-- `Ty.abiAt` reads at most `limit` values of no words into an array. -/
theorem capped_abiAt (limit : Nat) (f : Nat → U256) : (τ : Ty) → (base head : Nat) →
    Capped limit τ (τ.abiAt limit f base head)
  | .tuple τs _, base, head => by
    simp only [Ty.abiAt]
    split
    · exact cappedAll_abiAt limit f τs _ _
    · exact cappedAll_abiAt limit f τs _ _
  | .sum τs _ _, base, head => by
    simp only [Ty.abiAt]
    split
    · exact cappedAll_spread_gather limit τs _ _ (cappedAll_abiAt limit f τs _ _)
    · exact cappedAll_spread_gather limit τs _ _ (cappedAll_abiAt limit f τs _ _)
  | .vector a _ _, base, head => by
    simp only [Ty.abiAt]
    split
    · intro x mem
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
      exact capped_abiAt limit f a _ _
    · intro x mem
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
      exact capped_abiAt limit f a _ _
  | .array a, base, head => by
    simp only [Ty.abiAt]
    split
    · next le =>
      refine ⟨fun _ => by simpa using le, fun x mem => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
      exact capped_abiAt limit f a _ _
    · exact ⟨fun _ => Nat.zero_le _, fun _ mem => by cases mem⟩
  | .uint _, _, _ | .int _, _, _ | .wide _, _, _ | .address, _, _ | .bool, _, _
  | .fixed _, _, _ | .bytes, _, _ | .string, _, _ => trivial
/-- `capped_abiAt` of a tuple's values. -/
theorem cappedAll_abiAt (limit : Nat) (f : Nat → U256) : (τs : List Ty) → (base head : Nat) →
    CappedAll limit τs (Values.abiAt τs limit f base head)
  | [], _, _ => trivial
  | τ :: τs, base, head =>
    ⟨capped_abiAt limit f τ base head, cappedAll_abiAt limit f τs base _⟩
end

/-- Values are read from data exactly when the data holds their encoding
from `o` and their arrays of values of no words have at most as many
values as the data has words from `o`. -/
theorem read_capped (τs : List Ty) (data : ByteArray) (o : Nat) (within : o ≤ data.size)
    (small : data.size < 2 ^ 256) (vs : Values τs) :
    Values.read τs data o = some vs ↔ o + 32 * (Values.encode τs vs).length ≤ data.size ∧
      wordsFrom (dataWord data) o (Values.encode τs vs).length = Values.encode τs vs ∧
      CappedAll ((data.size - o) / 32) τs vs := by
  have ws : bytesWords data o ((data.size - o) / 32) =
      wordsFrom (dataWord data) o ((data.size - o) / 32) := rfl
  simp only [Values.read, show ¬ data.size < o by omega, ↓reduceIte, ws]
  constructor
  · intro found
    have capped : CappedAll ((data.size - o) / 32) τs vs := by
      have eq := found
      simp only [Values.decode] at eq
      split at eq
      · cases eq
        exact CappedAll.mono (Nat.le_of_eq (length_wordsFrom _ _ _)) τs _
          (cappedAll_abiAt (wordsFrom (dataWord data) o ((data.size - o) / 32)).length
            (fun i => (wordsFrom (dataWord data) o ((data.size - o) / 32)).getD i 0) τs 0 0)
      · cases eq
    obtain ⟨rest, eq⟩ := Values.decode_sound found
    have len := congrArg List.length eq
    rw [length_wordsFrom, List.length_append] at len
    have split := wordsFrom_add (dataWord data) o (Values.encode τs vs).length
      ((data.size - o) / 32 - (Values.encode τs vs).length)
    rw [Nat.add_sub_cancel' (by omega)] at split
    refine ⟨by omega, ?_, capped⟩
    rw [split] at eq
    exact (List.append_inj eq (by simp)).1
  · rintro ⟨ends, eq, capped⟩
    have split := wordsFrom_add (dataWord data) o (Values.encode τs vs).length
      ((data.size - o) / 32 - (Values.encode τs vs).length)
    rw [Nat.add_sub_cancel' (by omega)] at split
    have count : (Values.encode τs vs ++ wordsFrom (dataWord data)
        (o + 32 * (Values.encode τs vs).length)
        ((data.size - o) / 32 - (Values.encode τs vs).length)).length = (data.size - o) / 32 := by
      simp only [List.length_append, length_wordsFrom]
      have : (Values.encode τs vs).length ≤ (data.size - o) / 32 := by omega
      omega
    rw [split, eq]
    generalize wordsFrom (dataWord data) (o + 32 * (Values.encode τs vs).length)
      ((data.size - o) / 32 - (Values.encode τs vs).length) = rest at count ⊢
    have lenH := length_heads τs vs (Values.headSize τs)
    have lenE : (Values.encode τs vs).length =
        Values.headSize τs + (Values.tails τs vs).length := by
      simp [Values.encode, lenH]
    have hold := Ty.holds_getD
      (Values.heads τs vs (Values.headSize τs) ++ Values.tails τs vs) rest
    have read : Values.ofWords τs (Values.encode τs vs ++ rest) = vs := by
      show Values.abiAt τs (Values.encode τs vs ++ rest).length
        (fun i => (Values.encode τs vs ++ rest).getD i 0) 0 0 = vs
      refine readAllAt_heads τs vs (Values.headSize τs) (by omega) (by rw [count]; exact capped)
        (base := 0) (head := 0) hold.left (holds_at hold.right (by rw [lenH]))
        (by omega) (by simp only [List.length_append]; omega)
    simp [Values.decode, read]

/-- When the initial tail begins after the heads, the layout is exactly
the contiguous encoding, including the bound on zero-word arrays. -/
theorem layAll_encoding (W : Nat → U256) (base stop limit : Nat) (τs : List Ty)
    (small : Values.small τs = true) (vs : Values τs) :
    LayAll W stop limit base τs vs 0 (32 * Values.headSize τs) ↔
      base + 32 * (Values.encode τs vs).length ≤ stop ∧
      wordsFrom W base (Values.encode τs vs).length = Values.encode τs vs ∧
      CappedAll limit τs vs := by
  have all := layAll_iff W stop limit τs small vs base 0 (Values.headSize τs)
  simp only [Nat.mul_zero, Nat.add_zero] at all
  rw [all, Values.encode, List.length_append, length_heads,
    wordsFrom_append_iff _ _ _ _ _ _ (length_heads τs vs _)]
  constructor
  · rintro ⟨hs, ts, ends, capped⟩
    exact ⟨by omega, ⟨hs, ts⟩, capped⟩
  · rintro ⟨ends, ⟨hs, ts⟩, capped⟩
    exact ⟨hs, ts, by omega, capped⟩

/-- The payload starting at `o` can be read at any base. Offsets remain
relative to the start of their tuple. Only complete words within the
payload need to agree, and the count limit depends on its byte length. -/
theorem read_lay (τs : List Ty) (small : Values.small τs = true) (data : ByteArray)
    (o : Nat) (within : o ≤ data.size) (size : data.size < 2 ^ 256)
    (W : Nat → U256) (base stop : Nat) (bounds : stop = base + (data.size - o))
    (same : ∀ i, o + 32 * i + 32 ≤ data.size → W (base + 32 * i) = dataWord data (o + 32 * i))
    (vs : Values τs) :
    Values.read τs data o = some vs ↔
      LayAll W stop ((stop - base) / 32) base τs vs 0 (32 * Values.headSize τs) := by
  have words (n : Nat) (fits : o + 32 * n ≤ data.size) :
      wordsFrom W base n = wordsFrom (dataWord data) o n := by
    refine List.map_congr_left fun i mem => same i ?_
    have := List.mem_range.mp mem
    omega
  rw [read_capped τs data o within size vs, layAll_encoding W base stop _ τs small vs,
    show stop - base = data.size - o by omega]
  constructor
  · rintro ⟨end_, eq, capped⟩
    exact ⟨by omega, (words _ end_).trans eq, capped⟩
  · rintro ⟨end_, eq, capped⟩
    exact ⟨by omega, (words _ (by omega)).symm.trans eq, capped⟩

/-- The call payload starts after the selector. -/
theorem read_lay_calldata (τs : List Ty) (small : Values.small τs = true) (data : ByteArray)
    (size : data.size < 2 ^ 64) (four : 4 ≤ data.size) (vs : Values τs) :
    Values.read τs data 4 = some vs ↔
      LayAll (dataWord data) data.size ((data.size - 4) / 32) 4 τs vs 0
        (32 * Values.headSize τs) :=
  read_lay τs small data 4 four (by omega) (dataWord data) 4 data.size (by omega)
    (fun _ _ => rfl) vs

end Omegyu.Compile.Codec
