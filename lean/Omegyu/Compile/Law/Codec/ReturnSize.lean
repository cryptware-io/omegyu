import Omegyu.Compile.Law.Codec.PutNested

/-!
# Space for an ABI encoding

A byte string or an array occupies fewer than 2^59 words below the heap.
For dynamic elements this bounds the number of pointers, even when their
targets coincide. The bound counts their encodings separately.

Mutation checks on isolated copies. Charging only one repeated tail,
omitting a tuple head or omitting fixed-array offsets each breaks
`tailWords_bound`. Dropping the initial heap from the space check breaks
`encoding_fits`. The unchanged copy checks.
-/

namespace Omegyu.Compile.Codec

open Sim

theorem tailsOf_bound {a : Ty} {xs : List a.denote}
    (each : ∀ i (lt : i < xs.length), tailWords a xs[i] ≤ a.tailBound) :
    tailsOf a xs ≤ xs.length * a.tailBound := by
  induction xs with
  | nil => simp [tailsOf]
  | cons x xs ih =>
    rw [tailsOf_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun i lt => each (i + 1) (by simpa)) (each 0 (by simp))

theorem text_bound {M : Ir.Memory} {lo heap p : Nat} {x : List UInt8}
    (text : Text M lo heap p x) : chunks x.length + 1 ≤ 2 ^ 59 - 1 := by
  obtain ⟨_, top, high, _⟩ := text
  unfold chunks
  omega

mutual
theorem tailWords_bound {M : Ir.Memory} {lo heap : Nat} :
    (τ : Ty) → τ.small = true → (x : τ.denote) → (ws : List U256) →
    Leaves M lo heap τ x ws → tailWords τ x ≤ τ.tailBound
  | .string, _, x, _, ⟨_, _, text⟩ => by
    rw [tailWords_dynamic rfl, length_abi_string]
    exact text_bound text
  | .bytes, _, x, _, ⟨_, _, text⟩ => by
    rw [tailWords_dynamic rfl, length_abi_bytes]
    exact text_bound text
  | .array a, small, xs, _, ⟨p, _, _, top, high, _, each⟩ => by
    rw [tailWords_dynamic rfl, length_abi_array, Ty.tailBound]
    rw [Nat.mul_assoc] at top
    cases dyn : a.dynamic
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_comm xs.length a.size]
      omega
    · simp only [↓reduceIte]
      have count := Nat.le_mul_of_pos_left xs.length (Ty.size_pos a dyn)
      refine Nat.add_le_add_left ?_ _
      have tails := tailsOf_bound (a := a) (xs := xs) fun i lt =>
        tailWords_bound a small xs[i] _ (each i lt)
      exact Nat.le_trans (by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add_left tails _)
        (Nat.mul_le_mul_right (1 + a.tailBound) (show xs.length ≤ 2 ^ 59 - 2 by omega))
  | .vector a n p, small, xs, _, ⟨_, each⟩ => by
    simp only [Ty.small, Bool.and_eq_true] at small
    cases dyn : a.dynamic
    · simp [tailWords, Ty.dynamic, dyn]
    · rw [tailWords_dynamic (show (Ty.vector a n p).dynamic = true from dyn),
        length_abi_vector a n p dyn, Ty.tailBound, ite_eq_left dyn, Nat.mul_add, Nat.mul_one]
      apply Nat.add_le_add_left
      have bound := tailsOf_bound (a := a) (xs := xs.1) fun i lt =>
        tailWords_bound a small.2 xs.1[i] _ (each i lt)
      rwa [xs.2] at bound
  | .tuple τs ns, small, xs, ws, held => by
    simp only [tailWords, Ty.dynamic, Ty.tailBound, length_abi_tuple]
    split
    · exact Nat.add_le_add_left (tailsAll_bound τs (small_tuple small) xs ws held) _
    · exact Nat.le_refl _
  | .sum τs ns l, small, x, ws, ⟨_, held⟩ => by
    obtain ⟨few, ok⟩ := small_sum small
    simp only [tailWords, Ty.dynamic, Ty.tailBound, length_abi_sum τs ns l few]
    split
    · exact Nat.add_le_add_left (tailsAll_bound τs ok _ ws.tail held) _
    · exact Nat.le_refl _
  | .uint _, _, _, _, _ | .int _, _, _, _, _ | .wide _, _, _, _, _
  | .fixed _, _, _, _, _ | .address, _, _, _, _ | .bool, _, _, _, _ => Nat.le_refl 0

theorem tailsAll_bound {M : Ir.Memory} {lo heap : Nat} :
    (τs : List Ty) → Values.small τs = true → (xs : Values τs) → (ws : List U256) →
    LeavesAll M lo heap τs xs ws → tailsAll τs xs ≤ Values.tailBound τs
  | [], _, _, _, _ => Nat.le_refl 0
  | τ :: τs, small, (x, xs), ws, ⟨first, rest⟩ => by
    obtain ⟨ok, more⟩ := Values.small_cons.mp small
    exact Nat.add_le_add (tailWords_bound τ ok x _ first) (tailsAll_bound τs more xs _ rest)
end

/-- An encoding with an optional selector fits above the heap. The writer
checks the codec type bounds itself. -/
theorem encoding_fits {τs : List Ty} {header : Nat} (dyn : Values.dynamic τs = true)
    (ok : Values.encodable τs header = true) (small : Values.small τs = true)
    {M : Ir.Memory} {lo heap : Nat} {xs : Values τs} {ls : List U256}
    (held : LeavesAll M lo heap τs xs ls) (high : heap < 2 ^ 64) :
    heap + 32 * header + 32 * (Values.encode τs xs).length < 2 ^ 256 := by
  simp only [Values.encodable, dyn, Bool.not_true, Bool.false_or, decide_eq_true_eq] at ok
  have bound := tailsAll_bound τs small xs ls held
  rw [Values.encode, List.length_append, length_heads, length_tails]
  omega

end Omegyu.Compile.Codec
