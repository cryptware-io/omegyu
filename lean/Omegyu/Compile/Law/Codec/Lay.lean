import Omegyu.Compile.Law.Codec.Text

/-!
# Encoded values where the codec reads them

`Lay W stop limit b τ x h t`: the words `W` reads hold the value `x` of `τ`
as a component of a tuple at the byte address `b`, its head word at
`b + h` and, when it is dynamic, its encoding at `b + t`, all below `stop`.
It follows the checks the codec makes, a type at a time: a dynamic
component's head is the offset `t` where the tails so far end; a byte
string is its length, its bytes and zeros to a whole word; a dynamic tuple
or fixed array a tuple again; an array its count, at most `limit` when its
values have no words, then its values as a tuple; a dynamic sum its tag,
then its alternatives as a tuple, those it does not hold at their zeros.
`LayAll`: the components of a tuple in turn.  `tailWords τ x`: the words a
component takes past the head, `(τ.abi x).length` when it is dynamic.
-/

namespace Omegyu.Compile.Codec

/-- The words of a component's encoding in the tail of its tuple. -/
def tailWords (τ : Ty) (x : τ.denote) : Nat := if τ.dynamic then (τ.abi x).length else 0

/-- The words in the tail of the first `i` values of an array. -/
def tailsBefore (a : Ty) (xs : List a.denote) (i : Nat) : Nat :=
  ((xs.take i).map (tailWords a)).sum

/-- The words in the tail of the values of an array. -/
def tailsOf (a : Ty) (xs : List a.denote) : Nat := (xs.map (tailWords a)).sum

/-- A byte string at `a`: its length, then its bytes and zeros up to a
whole word, below `stop`. -/
def Texted (W : Nat → U256) (stop a : Nat) (x : List UInt8) : Prop :=
  wordsFrom W a (chunks x.length + 1) = BitVec.ofNat 256 x.length :: Bytes.pack x ∧
    a + 32 + 32 * chunks x.length ≤ stop

mutual
/-- The data holds `x` as a component of a tuple at `b`: its head at
`b + h`, a dynamic one's encoding at `b + t`. -/
def Lay (W : Nat → U256) (stop limit b : Nat) : (τ : Ty) → τ.denote → (h t : Nat) → Prop
  | .bytes, x, h, t | .string, x, h, t =>
    W (b + h) = BitVec.ofNat 256 t ∧ Texted W stop (b + t) x
  | .tuple τs ns, xs, h, t =>
    if Values.dynamic τs then
      W (b + h) = BitVec.ofNat 256 t ∧
        LayAll W stop limit (b + t) τs xs 0 (32 * Values.headSize τs)
    else wordsFrom W (b + h) (Ty.tuple τs ns).size = (Ty.tuple τs ns).encode xs
  | .vector a n p, xs, h, t =>
    if a.dynamic then
      W (b + h) = BitVec.ofNat 256 t ∧
        (∀ i (lt : i < xs.1.length),
          Lay W stop limit (b + t) a xs.1[i] (32 * i) (32 * n + 32 * tailsBefore a xs.1 i)) ∧
        b + t + 32 * n + 32 * tailsOf a xs.1 ≤ stop
    else wordsFrom W (b + h) (Ty.vector a n p).size = (Ty.vector a n p).encode xs
  | .array a, xs, h, t =>
    W (b + h) = BitVec.ofNat 256 t ∧ W (b + t) = BitVec.ofNat 256 xs.length ∧
      (a.size = 0 → xs.length ≤ limit) ∧
      if a.dynamic then
        (∀ i (lt : i < xs.length),
          Lay W stop limit (b + t + 32) a xs[i] (32 * i)
            (32 * xs.length + 32 * tailsBefore a xs i)) ∧
        b + t + 32 + 32 * xs.length + 32 * tailsOf a xs ≤ stop
      else
        wordsFrom W (b + t + 32) (xs.length * a.size) = (xs.map a.encode).flatten ∧
          b + t + 32 + 32 * (xs.length * a.size) ≤ stop
  | .sum τs ns l, v, h, t =>
    if Values.dynamic τs then
      W (b + h) = BitVec.ofNat 256 t ∧ W (b + t) = BitVec.ofNat 256 (Choice.index τs v) ∧
        LayAll W stop limit (b + t) τs (Choice.spread τs v) 32 (32 * (1 + Values.headSize τs))
    else wordsFrom W (b + h) (Ty.sum τs ns l).size = (Ty.sum τs ns l).encode v
  | .uint n, x, h, _ => wordsFrom W (b + h) (Ty.uint n).size = (Ty.uint n).encode x
  | .int n, x, h, _ => wordsFrom W (b + h) (Ty.int n).size = (Ty.int n).encode x
  | .wide k, x, h, _ => wordsFrom W (b + h) (Ty.wide k).size = (Ty.wide k).encode x
  | .address, x, h, _ => wordsFrom W (b + h) Ty.address.size = Ty.address.encode x
  | .bool, x, h, _ => wordsFrom W (b + h) Ty.bool.size = Ty.bool.encode x
  | .fixed n, x, h, _ => wordsFrom W (b + h) (Ty.fixed n).size = (Ty.fixed n).encode x
/-- The data holds the components of a tuple at `b`, their heads from
`b + h`, their tails from `b + t` on and ending by `stop`. -/
def LayAll (W : Nat → U256) (stop limit b : Nat) : (τs : List Ty) → Values τs → (h t : Nat) →
    Prop
  | [], _, _, t => b + t ≤ stop
  | τ :: τs, (x, xs), h, t =>
    Lay W stop limit b τ x h t ∧
      LayAll W stop limit b τs xs (h + 32 * τ.headSize) (t + 32 * tailWords τ x)
end

/-- The words of the tails of the components of a tuple. -/
def tailsAll : (τs : List Ty) → Values τs → Nat
  | [], _ => 0
  | τ :: τs, (x, xs) => tailWords τ x + tailsAll τs xs

/-- A static component is its words in the head. -/
theorem lay_static {W : Nat → U256} {stop limit b : Nat} {τ : Ty} (static : τ.dynamic = false)
    (x : τ.denote) (h t : Nat) :
    Lay W stop limit b τ x h t ↔ wordsFrom W (b + h) τ.size = τ.encode x := by
  cases τ with
  | tuple τs ns =>
    simp only [Ty.dynamic] at static
    simp only [Lay, static, Bool.false_eq_true, ↓reduceIte]
  | vector a n p =>
    simp only [Ty.dynamic] at static
    simp only [Lay, static, Bool.false_eq_true, ↓reduceIte]
  | sum τs ns l =>
    simp only [Ty.dynamic] at static
    simp only [Lay, static, Bool.false_eq_true, ↓reduceIte]
  | bytes | string | array a => simp [Ty.dynamic] at static
  | uint | int | wide | address | bool | fixed => simp only [Lay]

mutual
/-- A dynamic value has a leaf word at least: a fixed array is never empty. -/
theorem Ty.size_pos : (τ : Ty) → τ.dynamic = true → 0 < τ.size
  | .bytes, _ | .string, _ | .array _, _ => by simp [Ty.size]
  | .tuple τs _, dynamic => Values.size_pos τs dynamic
  | .vector a _ pos, dynamic => Nat.mul_pos pos (Ty.size_pos a dynamic)
  | .sum τs _ _, _ => by simp only [Ty.size, Ty.tagWords]; omega
  | .uint _, d | .int _, d | .wide _, d | .address, d | .bool, d | .fixed _, d => by
    simp [Ty.dynamic] at d
/-- `Ty.size_pos` of some types. -/
theorem Values.size_pos : (τs : List Ty) → Values.dynamic τs = true → 0 < Values.size τs
  | [], d => by simp [Values.dynamic] at d
  | τ :: τs, d => by
    simp only [Values.dynamic, Bool.or_eq_true] at d
    simp only [Values.size]
    rcases d with d | d
    · have := Ty.size_pos τ d; omega
    · have := Values.size_pos τs d; omega
end

/-- A component takes no more words in the head than it has leaves. -/
theorem Ty.headSize_le_size (τ : Ty) : τ.headSize ≤ τ.size := by
  cases d : τ.dynamic
  · simp [Ty.headSize, d]
  · simp only [Ty.headSize, d, ↓reduceIte]
    exact Ty.size_pos τ d

/-- The head of a tuple has no more words than its leaves. -/
theorem Values.headSize_le_size : (τs : List Ty) → Values.headSize τs ≤ Values.size τs
  | [] => by simp [Values.headSize, Values.size]
  | τ :: τs => by
    have := Values.headSize_le_size τs
    have := Ty.headSize_le_size τ
    simp only [Values.headSize, List.map_cons, List.sum_cons, Values.size] at *
    omega

/-- A static component takes no words in the tail. -/
theorem tailWords_static {τ : Ty} (static : τ.dynamic = false) (x : τ.denote) :
    tailWords τ x = 0 := by
  simp [tailWords, static]

end Omegyu.Compile.Codec
