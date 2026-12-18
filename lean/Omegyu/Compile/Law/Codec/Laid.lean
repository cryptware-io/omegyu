import Omegyu.Compile.Law.Codec.Text
import Omegyu.Compile.Law.Codec.Read

/-!
# Values read without nesting

A type is shallow when its values are byte strings or static (`shallow`).
`Laid` states what the codec checks of such values, one after the other:
the words of a static value at its head; for a byte string, the offset at
its head where the tails so far end, and its encoding there (`TextOk`).
`read_laid`: `Values.read` reads the values exactly when they are laid out
so, after a head that lies within the data.
-/

namespace Omegyu.Compile.Codec

/-- Whether values of a type are read without nesting: byte strings and
static values. -/
def shallow : Ty → Bool
  | .bytes | .string => true
  | τ => !τ.dynamic

theorem shallow_cases {τ : Ty} (found : shallow τ = true) :
    τ = .bytes ∨ τ = .string ∨ τ.dynamic = false := by
  cases τ <;> simp_all [shallow]

/-- `D` holds, from `b` and up to `stop`, the head of shallow values from
its byte `head` on, and their byte strings from its byte `t` on. -/
def Laid (D : Nat → UInt8) (b stop : Nat) : (τs : List Ty) → Values τs → (head t : Nat) → Prop
  | [], (), _, t => b + t ≤ stop
  | .bytes :: τs, (x, xs), head, t => wordOf D (b + head) = BitVec.ofNat 256 t ∧
    TextOk D (b + t) stop x ∧ Laid D b stop τs xs (head + 32) (t + (32 * chunks x.length + 32))
  | .string :: τs, (x, xs), head, t => wordOf D (b + head) = BitVec.ofNat 256 t ∧
    TextOk D (b + t) stop x ∧ Laid D b stop τs xs (head + 32) (t + (32 * chunks x.length + 32))
  | τ :: τs, (x, xs), head, t => wordsFrom (wordOf D) (b + head) τ.size = τ.encode x ∧
    Laid D b stop τs xs (head + 32 * τ.size) t

theorem laid_static {D : Nat → UInt8} {b stop : Nat} {τ : Ty} {τs : List Ty}
    (static : τ.dynamic = false) (x : τ.denote) (xs : Values τs) (head t : Nat) :
    Laid D b stop (τ :: τs) (x, xs) head t ↔
      wordsFrom (wordOf D) (b + head) τ.size = τ.encode x ∧
        Laid D b stop τs xs (head + 32 * τ.size) t := by
  cases τ <;> first | exact Iff.rfl | cases static

theorem length_heads : (τs : List Ty) → (vs : Values τs) → (T : Nat) →
    (Values.heads τs vs T).length = Values.headSize τs
  | [], _, _ => rfl
  | τ :: τs, (x, xs), T => by
    have rest := length_heads τs xs
    cases dyn : τ.dynamic
    · simp only [Values.heads, dyn, Bool.false_eq_true, ↓reduceIte, List.length_append,
        Ty.abi_of_static τ x dyn, Ty.length_encode τ x dyn, rest, Values.headSize, List.map_cons,
        List.sum_cons, Ty.headSize]
    · simp only [Values.heads, dyn, ↓reduceIte, List.length_cons, rest, Values.headSize,
        List.map_cons, List.sum_cons, Ty.headSize]
      omega

/-- Words from `a` are some words followed by others exactly when they
start with the first and go on with the others. -/
theorem wordsFrom_append_iff (W : Nat → U256) (a n k : Nat) (xs ys : List U256)
    (len : xs.length = n) :
    wordsFrom W a (n + k) = xs ++ ys ↔ wordsFrom W a n = xs ∧ wordsFrom W (a + 32 * n) k = ys := by
  rw [wordsFrom_add]
  constructor
  · intro same
    exact List.append_inj same (by rw [length_wordsFrom, len])
  · rintro ⟨first, rest⟩
    rw [first, rest]

theorem length_text (x : List UInt8) : (Ty.string.encode x).length = chunks x.length + 1 := by
  simp [encode_string, Bytes.length_pack, chunks]

theorem wordsFrom_one (W : Nat → U256) (a : Nat) : wordsFrom W a 1 = [W a] := rfl

/-- The step of `laid_iff` for a byte string, of either type. -/
theorem laid_text (D : Nat → UInt8) (b stop : Nat) (τs : List Ty) (xs : Values τs)
    (x : List UInt8) (h T : Nat)
    (ih : Laid D b stop τs xs (32 * (h + 1)) (32 * (T + (chunks x.length + 1))) ↔
      wordsFrom (wordOf D) (b + 32 * (h + 1)) (Values.headSize τs) =
          Values.heads τs xs (T + (chunks x.length + 1)) ∧
        wordsFrom (wordOf D) (b + 32 * (T + (chunks x.length + 1))) (Values.tails τs xs).length =
          Values.tails τs xs ∧
        b + 32 * (T + (chunks x.length + 1)) + 32 * (Values.tails τs xs).length ≤ stop) :
    (wordOf D (b + 32 * h) = BitVec.ofNat 256 (32 * T) ∧ TextOk D (b + 32 * T) stop x ∧
        Laid D b stop τs xs (32 * h + 32) (32 * T + (32 * chunks x.length + 32))) ↔
      wordsFrom (wordOf D) (b + 32 * h) (1 + Values.headSize τs) =
          BitVec.ofNat 256 (32 * T) :: Values.heads τs xs (T + (Ty.string.encode x).length) ∧
        wordsFrom (wordOf D) (b + 32 * T) (Ty.string.encode x ++ Values.tails τs xs).length =
          Ty.string.encode x ++ Values.tails τs xs ∧
        b + 32 * T + 32 * (Ty.string.encode x ++ Values.tails τs xs).length ≤ stop := by
  have len := length_text x
  rw [show 32 * h + 32 = 32 * (h + 1) by omega,
    show 32 * T + (32 * chunks x.length + 32) = 32 * (T + (chunks x.length + 1)) by omega, ih,
    List.length_append, len, ← List.singleton_append,
    wordsFrom_append_iff _ _ _ _ _ _ List.length_singleton,
    wordsFrom_append_iff _ _ _ _ _ _ len, wordsFrom_one, List.singleton_inj,
    show b + 32 * (h + 1) = b + 32 * h + 32 * 1 by omega,
    show b + 32 * (T + (chunks x.length + 1)) = b + 32 * T + 32 * (chunks x.length + 1) by omega]
  unfold TextOk
  rw [← encode_string]
  constructor
  · rintro ⟨first, ⟨words, _⟩, heads, tails, ends⟩
    exact ⟨⟨first, heads⟩, ⟨words, tails⟩, by omega⟩
  · rintro ⟨⟨first, heads⟩, ⟨words, tails⟩, ends⟩
    exact ⟨first, ⟨words, by omega⟩, heads, tails, by omega⟩

/-- `Laid` against the ABI's head and tails, for values whose byte strings
start `32 * T` bytes from `b`. -/
theorem laid_iff (D : Nat → UInt8) (b stop : Nat) : (τs : List Ty) →
    (∀ τ ∈ τs, shallow τ = true) → (vs : Values τs) → (h T : Nat) →
    (Laid D b stop τs vs (32 * h) (32 * T) ↔
      wordsFrom (wordOf D) (b + 32 * h) (Values.headSize τs) = Values.heads τs vs T ∧
        wordsFrom (wordOf D) (b + 32 * T) (Values.tails τs vs).length = Values.tails τs vs ∧
          b + 32 * T + 32 * (Values.tails τs vs).length ≤ stop)
  | [], _, (), h, T => by
    simp [Laid, Values.heads, Values.tails, Values.headSize, wordsFrom]
  | τ :: τs, all, (x, xs), h, T => by
    have rest := laid_iff D b stop τs (fun σ mem => all σ (List.mem_cons_of_mem _ mem)) xs
    rcases shallow_cases (all τ List.mem_cons_self) with rfl | rfl | static
    · exact laid_text D b stop τs xs x h T (rest (h + 1) _)
    · exact laid_text D b stop τs xs x h T (rest (h + 1) _)
    · have len := Ty.length_encode τ x static
      have ih := rest (h + τ.size) T
      rw [show b + 32 * (h + τ.size) = b + 32 * h + 32 * τ.size by omega] at ih
      simp only [Values.heads, Values.tails, Values.headSize, List.map_cons, List.sum_cons,
        Ty.headSize, static, Bool.false_eq_true, ↓reduceIte, Ty.abi_of_static τ x static]
      rw [laid_static static, show 32 * h + 32 * τ.size = 32 * (h + τ.size) by omega, ih,
        wordsFrom_append_iff _ _ _ _ _ _ len]
      exact ⟨fun ⟨e, hs, ts, ends⟩ => ⟨⟨e, hs⟩, ts, ends⟩,
        fun ⟨⟨e, hs⟩, ts, ends⟩ => ⟨e, hs, ts, ends⟩⟩

theorem sized_of_shallow : (τs : List Ty) → (∀ τ ∈ τs, shallow τ = true) →
    Values.sized τs = true
  | [], _ => rfl
  | τ :: τs, all => by
    have rest := sized_of_shallow τs fun σ mem => all σ (List.mem_cons_of_mem _ mem)
    simp only [Values.sized, rest, Bool.and_true]
    rcases shallow_cases (all τ List.mem_cons_self) with rfl | rfl | static
    · rfl
    · rfl
    · exact sized_of_static τ static

/-- Values are read from data exactly when the data holds their encoding
from `o`. -/
theorem read_iff (τs : List Ty) (sized : Values.sized τs = true) (data : ByteArray) (o : Nat)
    (within : o ≤ data.size) (small : data.size < 2 ^ 256) (vs : Values τs) :
    Values.read τs data o = some vs ↔ o + 32 * (Values.encode τs vs).length ≤ data.size ∧
      wordsFrom (dataWord data) o (Values.encode τs vs).length = Values.encode τs vs := by
  have ws : bytesWords data o ((data.size - o) / 32) =
      wordsFrom (dataWord data) o ((data.size - o) / 32) := rfl
  simp only [Values.read, show ¬ data.size < o by omega, ↓reduceIte, ws]
  constructor
  · intro found
    obtain ⟨rest, eq⟩ := Values.decode_sound found
    have len := congrArg List.length eq
    rw [length_wordsFrom, List.length_append] at len
    have split := wordsFrom_add (dataWord data) o (Values.encode τs vs).length
      ((data.size - o) / 32 - (Values.encode τs vs).length)
    rw [Nat.add_sub_cancel' (by omega)] at split
    refine ⟨by omega, ?_⟩
    rw [split] at eq
    exact (List.append_inj eq (by simp)).1
  · rintro ⟨ends, eq⟩
    have split := wordsFrom_add (dataWord data) o (Values.encode τs vs).length
      ((data.size - o) / 32 - (Values.encode τs vs).length)
    rw [Nat.add_sub_cancel' (by omega)] at split
    rw [split, eq]
    exact Values.decode_encode τs vs _ sized (by omega)

/-- Shallow values are read from the call data after the selector exactly
when they are laid out as the codec checks. -/
theorem read_laid (τs : List Ty) (all : ∀ τ ∈ τs, shallow τ = true) (data : ByteArray)
    (small : data.size < 2 ^ 64) (four : 4 ≤ data.size) (vs : Values τs) :
    Values.read τs data 4 = some vs ↔
      Laid (dataByte data) 4 data.size τs vs 0 (32 * Values.headSize τs) := by
  have W : dataWord data = wordOf (dataByte data) := funext (dataWord_wordOf data)
  have laid := laid_iff (dataByte data) 4 data.size τs all vs 0 (Values.headSize τs)
  rw [Nat.mul_zero, Nat.add_zero] at laid
  rw [read_iff τs (sized_of_shallow τs all) data 4 four (by omega) vs, laid]
  simp only [Values.encode, List.length_append, length_heads, W]
  rw [wordsFrom_append_iff _ _ _ _ _ _ (length_heads τs vs _)]
  constructor
  · rintro ⟨ends, hs, ts⟩
    exact ⟨hs, ts, by omega⟩
  · rintro ⟨hs, ts, ends⟩
    exact ⟨by omega, hs, ts⟩

end Omegyu.Compile.Codec
