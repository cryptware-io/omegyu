import Omegyu.Data.Word

/-!
# Types of the contract language

The types a contract computes with, stores and passes across its interface.
Each denotes a Lean type, which is what proofs see.  A width is bounded by
its type, so every value fits its words.

A value has words (`Ty.encode`): a static value a fixed number of them,
`Ty.size`, which for an integer wider than a word is its limbs; a byte
string its length, then its bytes, 32 to a word; an
array its length, then the words of each of its values in turn; a tuple
and a fixed array the words of each member in turn.  These
are the words storage holds and the words of a mapping key.  They are read
back from wherever words are (`Ty.decodeAt`), so the same definition reads
storage and a list of words.

Where a value is computed, a static value is its words and a dynamic one
is one word, a reference; `Ty.size` counts those.

A tuple's members and a sum's alternatives are lists of types, so the
definitions on types recurse through lists of them too: each comes with
its `Values` counterpart, and the meaning with `Choice`, the sum's.  A
sum's words are its tag, the index of its alternative, then the words of
every alternative, zeros for those it does not hold: the words of the
tuple of the tag and the alternatives.
-/

namespace Omegyu

/-! ## Bytes and words -/

namespace Bytes

/-- The byte of a word at an index, the most significant first. -/
def ofWordAt (w : U256) (i : Nat) : UInt8 := UInt8.ofNat (w.toNat / 256 ^ (31 - i) % 256)

/-- The 32 bytes of a word, the most significant first. -/
def ofWord (w : U256) : List UInt8 := (List.range 32).map (ofWordAt w)

/-- Exact-width network order, including leading zero bytes. -/
def bigEndian {n : Fin 257} (x : BitVec n.val) (_ : n.val % 8 = 0) : List UInt8 :=
  (ofWord (x.setWidth 256)).drop (32 - n.val / 8)

/-- The number a byte string denotes, the first byte the most significant. -/
def toNat : List UInt8 → Nat := List.foldl (fun n b => n * 256 + b.toNat) 0

/-- The first 32 bytes as a word, zeros standing in for those missing. -/
def toWord (bs : List UInt8) : U256 :=
  BitVec.ofNat 256 (toNat ((List.range 32).map fun i => bs.getD i 0))

/-- The words holding a byte string, 32 bytes to a word, the last one
padded with zeros. -/
def pack (bs : List UInt8) : List U256 :=
  (List.range ((bs.length + 31) / 32)).map fun k => toWord (bs.drop (32 * k))

/-- The bytes of some words. -/
def unpack (ws : List U256) : List UInt8 := ws.flatMap ofWord

/-- The byte string whose length is the word at an index and whose bytes
are in the words after it. -/
def read (f : Nat → U256) (i : Nat) : List UInt8 :=
  let n := (f i).toNat
  (unpack ((List.range ((n + 31) / 32)).map fun k => f (i + 1 + k))).take n

end Bytes

/-! ## Limbs

An integer wider than a word is a number of words, its limbs, the most
significant first: the words of the number written in base `2 ^ 256`. -/

namespace Limbs

/-- The `count` limbs of a number modulo `2 ^ (256 * count)`. -/
def ofNat : (count : Nat) → Nat → List U256
  | 0, _ => []
  | count + 1, n => BitVec.ofNat 256 (n / 2 ^ (256 * count)) :: ofNat count n

/-- The number that `count` limbs from an index make. -/
def toNat : (count : Nat) → (Nat → U256) → Nat → Nat
  | 0, _, _ => 0
  | count + 1, f, i => (f i).toNat * 2 ^ (256 * count) + toNat count f (i + 1)

@[simp] theorem length_ofNat : (count n : Nat) → (ofNat count n).length = count
  | 0, _ => rfl
  | count + 1, _ => by simp [ofNat, length_ofNat count]

end Limbs

/-- A type of the contract language. -/
inductive Ty where
  /-- An unsigned integer of at most 256 bits. -/
  | uint (bits : Fin 257)
  /-- A signed integer of at most 256 bits, in two's complement.  Its word
  is its value sign-extended to 256 bits, as the ABI has it. -/
  | int (bits : Fin 257)
  | address
  | bool
  /-- A string of at most 32 bytes, Solidity's `bytesN`. -/
  | fixed (size : Fin 33)
  /-- A value of each member type in order, Solidity's tuple `(T1,…,Tk)`.
  The names of a struct's members, one each, are kept for the ABI's JSON
  alone; nothing reads a member by its name.  `tuple []` is `unit`. -/
  | tuple (members : List Ty) (names : List String := [])
  /-- A string of any number of bytes, Solidity's `bytes`. -/
  | bytes
  /-- The same, meant as text: Solidity's `string`.  The bytes are not
  required to be UTF-8, as Solidity does not require it. -/
  | string
  /-- Any number of values of one type, Solidity's `T[]`. -/
  | array (elem : Ty)
  /-- `count` values of one type, Solidity's `T[count]`.  There is no
  `T[0]`, which Solidity refuses too. -/
  | vector (elem : Ty) (count : Nat) (pos : 0 < count := by decide)
  /-- An unsigned integer of `256 * (extra + 2)` bits: `wide 0` has 512.  On
  the wire it is a tuple of `extra + 2` `uint256`s, its limbs. -/
  | wide (extra : Nat)
  /-- A value of one of the alternatives, with its index, the tag: an enum
  when no alternative has words.  `names` names the alternatives and `label`
  the type, for the ABI's JSON alone; code and laws select an alternative
  by its position, a typed `Member`.  A nested inductive cannot carry the
  proof that a list is not empty, so `sum []` exists, with one value, since
  every type has a zero; nothing derives it and the compiler refuses it. -/
  | sum (alts : List Ty) (names : List String := []) (label : String := "")
  deriving Repr, Inhabited

namespace Ty

/-- No value: the tuple of no members. -/
@[match_pattern] abbrev unit : Ty := .tuple []

/-! ### Equality

Lean derives no equality for a type nested in lists, so it is a Boolean
comparison, which the kernel computes, and its proof. -/

mutual
/-- Whether two types are the same. -/
def same : Ty → Ty → Bool
  | uint m, uint n | int m, int n => decide (m = n)
  | address, address | bool, bool | bytes, bytes | string, string => true
  | fixed m, fixed n => decide (m = n)
  | tuple as ns, tuple bs ms => sameAll as bs && decide (ns = ms)
  | array a, array b => same a b
  | vector a m _, vector b n _ => same a b && decide (m = n)
  | wide j, wide k => decide (j = k)
  | sum as ns l, sum bs ms k => sameAll as bs && decide (ns = ms) && decide (l = k)
  | _, _ => false
/-- Whether two lists of types are the same. -/
def sameAll : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && sameAll as bs
  | _, _ => false
end

mutual
theorem same_refl : (a : Ty) → a.same a = true
  | uint _ | int _ | address | bool | fixed _ | bytes | string | wide _ => by simp [same]
  | tuple as _ | sum as _ _ => by simp [same, sameAll_refl as]
  | array a => by simp [same, same_refl a]
  | vector a _ _ => by simp [same, same_refl a]
theorem sameAll_refl : (as : List Ty) → sameAll as as = true
  | [] => rfl
  | a :: as => by simp [sameAll, same_refl a, sameAll_refl as]
end

mutual
theorem eq_of_same : (a b : Ty) → a.same b = true → a = b
  | uint _, b, h | int _, b, h | address, b, h | bool, b, h | fixed _, b, h | bytes, b, h
  | string, b, h | wide _, b, h => by cases b <;> simp_all [same]
  | tuple as _, b, h => by
    cases b with
    | tuple bs _ =>
      simp only [same, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [eq_of_sameAll as bs h.1, h.2]
    | _ => simp [same] at h
  | array a, b, h => by
    cases b with
    | array b => rw [eq_of_same a b (by simpa [same] using h)]
    | _ => simp [same] at h
  | vector a _ _, b, h => by
    cases b with
    | vector b _ _ =>
      simp only [same, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [eq_of_same a b h.1]
      cases h.2
      rfl
    | _ => simp [same] at h
  | sum as _ _, b, h => by
    cases b with
    | sum bs _ _ =>
      simp only [same, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [eq_of_sameAll as bs h.1.1, h.1.2, h.2]
    | _ => simp [same] at h
theorem eq_of_sameAll : (as bs : List Ty) → sameAll as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [sameAll, Bool.and_eq_true] at h
    rw [eq_of_same a b h.1, eq_of_sameAll as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [sameAll] at h
end

instance : DecidableEq Ty := fun a b =>
  if h : a.same b then isTrue (eq_of_same a b h) else isFalse fun e => h (e ▸ same_refl a)

abbrev u256 : Ty := .uint ⟨256, by decide⟩
abbrev u160 : Ty := .uint ⟨160, by decide⟩
abbrev u128 : Ty := .uint ⟨128, by decide⟩
abbrev u64 : Ty := .uint ⟨64, by decide⟩
abbrev u32 : Ty := .uint ⟨32, by decide⟩
abbrev u16 : Ty := .uint ⟨16, by decide⟩
abbrev u8 : Ty := .uint ⟨8, by decide⟩
abbrev i256 : Ty := .int ⟨256, by decide⟩
abbrev i128 : Ty := .int ⟨128, by decide⟩
abbrev i64 : Ty := .int ⟨64, by decide⟩
abbrev i32 : Ty := .int ⟨32, by decide⟩
abbrev i8 : Ty := .int ⟨8, by decide⟩
abbrev bytes32 : Ty := .fixed ⟨32, by decide⟩
abbrev bytes4 : Ty := .fixed ⟨4, by decide⟩
abbrev u512 : Ty := .wide 0
abbrev u768 : Ty := .wide 1
abbrev u1024 : Ty := .wide 2

end Ty

mutual
/-- The Lean type of a type's values. -/
@[reducible] def Ty.denote : Ty → Type
  | .uint n => BitVec n.val
  | .int n => BitVec n.val
  | .wide k => BitVec (256 * (k + 2))
  | .address => Address
  | .bool => Bool
  | .fixed n => BitVec (8 * n.val)
  | .tuple τs _ => Values τs
  | .bytes => List UInt8
  | .string => List UInt8
  | .array a => List a.denote
  | .vector a n _ => { xs : List a.denote // xs.length = n }
  | .sum alts _ _ => Choice alts
/-- A value of each of some types, in order: the members of a tuple, the
arguments of a method. -/
@[reducible] def Values : List Ty → Type
  | [] => Unit
  | τ :: τs => τ.denote × Values τs
/-- A value of one of some types: Lean's sum `α ⊕ β ⊕ …` of their meanings,
which the last ends, so that a sum of one type is a value of that type and
a sum of none is `()`. -/
@[reducible] def Choice : List Ty → Type
  | [] => Unit
  | [τ] => τ.denote
  | τ :: σ :: τs => τ.denote ⊕ Choice (σ :: τs)
end

mutual
@[instance_reducible] def Ty.decEqDenote : (τ : Ty) → DecidableEq τ.denote
  | .uint _ => inferInstanceAs (DecidableEq (BitVec _))
  | .int _ => inferInstanceAs (DecidableEq (BitVec _))
  | .wide _ => inferInstanceAs (DecidableEq (BitVec _))
  | .address => inferInstanceAs (DecidableEq (BitVec _))
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .fixed _ => inferInstanceAs (DecidableEq (BitVec _))
  | .tuple τs _ => Values.decEq τs
  | .bytes => inferInstanceAs (DecidableEq (List UInt8))
  | .string => inferInstanceAs (DecidableEq (List UInt8))
  | .array a =>
    have := Ty.decEqDenote a
    inferInstanceAs (DecidableEq (List _))
  | .vector a _ _ =>
    have := Ty.decEqDenote a
    inferInstanceAs (DecidableEq (Subtype _))
  | .sum alts _ _ => Choice.decEq alts
@[instance_reducible] def Values.decEq : (τs : List Ty) → DecidableEq (Values τs)
  | [] => inferInstanceAs (DecidableEq Unit)
  | τ :: τs =>
    have := Ty.decEqDenote τ
    have := Values.decEq τs
    inferInstanceAs (DecidableEq (_ × _))
/-- Equality of alternatives, written out so that no cast is computed: a
cast along a proof of equality makes the kernel reduce the proof. -/
@[instance_reducible] def Choice.decEq : (τs : List Ty) → DecidableEq (Choice τs)
  | [] => inferInstanceAs (DecidableEq Unit)
  | [τ] => Ty.decEqDenote τ
  | τ :: σ :: τs => fun
    | .inl x, .inl y =>
      have := Ty.decEqDenote τ
      if h : x = y then isTrue (h ▸ rfl) else isFalse fun e => h (Sum.inl.inj e)
    | .inr x, .inr y =>
      have := Choice.decEq (σ :: τs)
      if h : x = y then isTrue (h ▸ rfl) else isFalse fun e => h (Sum.inr.inj e)
    | .inl _, .inr _ | .inr _, .inl _ => isFalse nofun
end

attribute [instance] Ty.decEqDenote Values.decEq Choice.decEq

mutual
/-- The zero of a type, which unwritten storage reads as. -/
def Ty.zero : (τ : Ty) → τ.denote
  | .uint _ => 0#_
  | .int _ => 0#_
  | .wide _ => 0#_
  | .address => 0#_
  | .bool => false
  | .fixed _ => 0#_
  | .tuple τs _ => Values.zero τs
  | .bytes => []
  | .string => []
  | .array _ => []
  | .vector a n _ => ⟨List.replicate n a.zero, by simp⟩
  | .sum alts _ _ => Choice.zero alts
/-- The zeros of some types. -/
def Values.zero : (τs : List Ty) → Values τs
  | [] => ()
  | τ :: τs => (τ.zero, Values.zero τs)
/-- The zero of the first alternative. -/
def Choice.zero : (τs : List Ty) → Choice τs
  | [] => ()
  | [τ] => τ.zero
  | τ :: _ :: _ => .inl τ.zero
end

instance (τ : Ty) : Inhabited τ.denote := ⟨τ.zero⟩

namespace Choice

/-- The index of a value's alternative. -/
def index : (τs : List Ty) → Choice τs → Nat
  | [], _ | [_], _ => 0
  | _ :: _ :: _, .inl _ => 0
  | _ :: σ :: τs, .inr x => index (σ :: τs) x + 1

/-- A value of each alternative: the value's own at its index and zeros at
the others, which is what a sum's words hold. -/
def spread : (τs : List Ty) → Choice τs → Values τs
  | [], _ => ()
  | [_], x => (x, ())
  | _ :: σ :: τs, .inl x => (x, Values.zero (σ :: τs))
  | τ :: σ :: τs, .inr x => (τ.zero, spread (σ :: τs) x)

/-- Among values of each alternative, the one at an index, as a value of
one of them: the last from its index on. -/
def gather : (τs : List Ty) → Nat → Values τs → Choice τs
  | [], _, _ => ()
  | [_], _, (x, ()) => x
  | _ :: _ :: _, 0, (x, _) => .inl x
  | _ :: σ :: τs, i + 1, (_, xs) => .inr (gather (σ :: τs) i xs)

end Choice

/-- The words of a sum's tag, the index of its alternative: one, unless it
has `2 ^ 256` alternatives or more, which no list written down has. -/
def Ty.tagWords (count : Nat) : Nat := count / 2 ^ 256 + 1

/-- The bits of a sum's tag in a signature: the fewest whole bytes that
hold the last index, so 8 for at most 256 alternatives, a Solidity enum's
`uint8`. -/
def Ty.tagBits (count : Nat) : Nat :=
  8 * ((List.range 32).find? (fun k => count ≤ 256 ^ (k + 1))).getD 31 + 8

/-- A sum's tag in a signature: a `uint` of `Ty.tagBits`, or limbs as a
wide integer's past one word. -/
def Ty.tagName (count : Nat) : String :=
  if Ty.tagWords count = 1 then s!"uint{Ty.tagBits count}"
  else "(" ++ ",".intercalate (List.replicate (Ty.tagWords count) "uint256") ++ ")"

mutual
/-- Whether the number of a value's words depends on the value. -/
def Ty.dynamic : Ty → Bool
  | .bytes | .string | .array _ => true
  | .tuple τs _ | .sum τs _ _ => Values.dynamic τs
  | .vector a _ _ => a.dynamic
  | _ => false
/-- Whether some of the types are dynamic. -/
def Values.dynamic : List Ty → Bool
  | [] => false
  | τ :: τs => τ.dynamic || Values.dynamic τs
end

mutual
/-- The number of words of a value where it is computed: a byte string or
an array is one word, a tuple or fixed array the words of its members, a
sum its tag and the words of every alternative, and any other value its
words. -/
def Ty.size : Ty → Nat
  | .tuple τs _ => Values.size τs
  | .vector a n _ => n * a.size
  | .wide k => k + 2
  | .sum τs _ _ => Ty.tagWords τs.length + Values.size τs
  | _ => 1
/-- The number of words of some values where they are computed. -/
def Values.size : List Ty → Nat
  | [] => 0
  | τ :: τs => τ.size + Values.size τs
end

mutual
/-- Whether every array in a type has values of at least one word.  An
array of values of no words, such as `unit`, takes one word whatever its
length, so nothing bounds the length by the words read and lengths that
differ by `2 ^ 256` are encoded alike.  Solidity has no such type.  The
ABI's laws ask for sized types, and the compiler refuses the others. -/
def Ty.sized : Ty → Bool
  | .tuple τs _ | .sum τs _ _ => Values.sized τs
  | .array a => a.sized && decide (0 < a.size)
  | .vector a _ _ => a.sized
  | _ => true
/-- Whether every array in the types has values of at least one word. -/
def Values.sized : List Ty → Bool
  | [] => true
  | τ :: τs => τ.sized && Values.sized τs
end

mutual
/-- The words of a value.  Integers and addresses are in the low bits and
fixed byte strings in the high ones, as the ABI lays out a static value; a
signed integer is sign-extended; a byte string is its length, then its
bytes; a wide integer its limbs; a sum its tag, then the words of each
alternative, those not held being zeros. -/
def Ty.encode : (τ : Ty) → τ.denote → List U256
  | .uint _, v => [v.setWidth 256]
  | .int _, v => [v.signExtend 256]
  | .wide k, v => Limbs.ofNat (k + 2) v.toNat
  | .address, v => [v.setWidth 256]
  | .bool, v => [if v then 1 else 0]
  | .fixed n, v => [v.setWidth 256 <<< (256 - 8 * n.val)]
  | .tuple τs _, vs => Values.words τs vs
  | .bytes, v => BitVec.ofNat 256 v.length :: Bytes.pack v
  | .string, v => BitVec.ofNat 256 v.length :: Bytes.pack v
  | .array a, vs => BitVec.ofNat 256 vs.length :: vs.flatMap a.encode
  | .vector a _ _, vs => vs.1.flatMap a.encode
  | .sum τs _ _, v =>
    Limbs.ofNat (Ty.tagWords τs.length) (Choice.index τs v)
      ++ Values.words τs (Choice.spread τs v)
/-- The words of some values one after the other, as they are where code
computes with them. -/
def Values.words : (τs : List Ty) → Values τs → List U256
  | [], _ => []
  | τ :: τs, (x, xs) => τ.encode x ++ Values.words τs xs
end

namespace Ty

/-- The words that `count` values in a row take from an index, each taking
what `span` gives at its own index. -/
def spanMany (span : Nat → Nat) : (count i : Nat) → Nat
  | 0, _ => 0
  | count + 1, i => span i + spanMany span count (i + span i)

/-- The `count` values in a row from an index, each read by `read` at its
own index and followed by the next after what `span` gives there. -/
def readMany {α : Type} (span : Nat → Nat) (read : Nat → α) : (count i : Nat) → List α
  | 0, _ => []
  | count + 1, i => read i :: readMany span read count (i + span i)

@[simp] theorem length_readMany {α : Type} (span : Nat → Nat) (read : Nat → α) :
    (count i : Nat) → (readMany span read count i).length = count
  | 0, _ => rfl
  | count + 1, i => by simp [readMany, length_readMany span read count]

end Ty

mutual
/-- The number of words the value at an index takes. -/
def Ty.spanAt : Ty → (Nat → U256) → Nat → Nat
  | .tuple τs _, f, i => Values.spanAt τs f i
  | .bytes, f, i => 1 + ((f i).toNat + 31) / 32
  | .string, f, i => 1 + ((f i).toNat + 31) / 32
  | .array a, f, i => 1 + Ty.spanMany (a.spanAt f) (f i).toNat (i + 1)
  | .vector a n _, f, i => Ty.spanMany (a.spanAt f) n i
  | .wide k, _, _ => k + 2
  | .sum τs _ _, f, i => Ty.tagWords τs.length + Values.spanAt τs f (i + Ty.tagWords τs.length)
  | _, _, _ => 1
/-- The number of words the values at an index take, one after the other. -/
def Values.spanAt : List Ty → (Nat → U256) → Nat → Nat
  | [], _, _ => 0
  | τ :: τs, f, i => τ.spanAt f i + Values.spanAt τs f (i + τ.spanAt f i)
end

mutual
/-- The value whose words start at an index, reading only the bits the
type has. -/
def Ty.decodeAt : (τ : Ty) → (Nat → U256) → Nat → τ.denote
  | .uint _, f, i => (f i).setWidth _
  | .int _, f, i => (f i).setWidth _
  | .wide k, f, i => BitVec.ofNat _ (Limbs.toNat (k + 2) f i)
  | .address, f, i => (f i).setWidth _
  | .bool, f, i => f i != 0
  | .fixed n, f, i => (f i >>> (256 - 8 * n.val)).setWidth _
  | .tuple τs _, f, i => Values.decodeAt τs f i
  | .bytes, f, i => Bytes.read f i
  | .string, f, i => Bytes.read f i
  | .array a, f, i => Ty.readMany (a.spanAt f) (a.decodeAt f) (f i).toNat (i + 1)
  | .vector a n _, f, i =>
    ⟨Ty.readMany (a.spanAt f) (a.decodeAt f) n i, Ty.length_readMany _ _ n i⟩
  | .sum τs _ _, f, i =>
    Choice.gather τs (Limbs.toNat (Ty.tagWords τs.length) f i)
      (Values.decodeAt τs f (i + Ty.tagWords τs.length))
/-- The values whose words start at an index, one after the other. -/
def Values.decodeAt : (τs : List Ty) → (Nat → U256) → Nat → Values τs
  | [], _, _ => ()
  | τ :: τs, f, i => (τ.decodeAt f i, Values.decodeAt τs f (i + τ.spanAt f i))
end

mutual
/-- The type's name in a Solidity signature. -/
def Ty.abiName : Ty → String
  | .uint n => s!"uint{n.val}"
  | .int n => s!"int{n.val}"
  | .wide k => "(" ++ ",".intercalate (List.replicate (k + 2) "uint256") ++ ")"
  | .address => "address"
  | .bool => "bool"
  | .fixed n => s!"bytes{n.val}"
  | .tuple τs _ => "(" ++ Ty.abiNames τs ++ ")"
  | .bytes => "bytes"
  | .string => "string"
  | .array a => a.abiName ++ "[]"
  | .vector a n _ => a.abiName ++ s!"[{n}]"
  | .sum τs _ _ =>
    let tag := Ty.tagName τs.length
    if Values.size τs = 0 then tag else "(" ++ tag ++ Ty.abiAlts τs ++ ")"
/-- The names of types in a signature, separated by commas. -/
def Ty.abiNames : List Ty → String
  | [] => ""
  | [τ] => τ.abiName
  | τ :: τs => τ.abiName ++ "," ++ Ty.abiNames τs
/-- The names of the alternatives of a sum that have words, each after a
comma: an alternative without words has nothing on the wire. -/
def Ty.abiAlts : List Ty → String
  | [] => ""
  | τ :: τs => (if τ.size = 0 then "" else "," ++ τ.abiName) ++ Ty.abiAlts τs
end

namespace Ty

/-- The value some words hold. -/
def decode (τ : Ty) (ws : List U256) : τ.denote := τ.decodeAt (fun i => ws.getD i 0) 0

/-- Whether words are the encoding of a static value: what a contract
checks of its call data before it reads them. -/
def valid (τ : Ty) (ws : List U256) : Bool :=
  ws.length == τ.size && τ.encode (τ.decode ws) == ws

end Ty

/-- Where a type is among some types: the first, or among the rest.  It
selects a member of a tuple by its position, so that what code or a law
reads of a struct is typed, never found by a name. -/
inductive Member : List Ty → Ty → Type where
  | here {τ τs} : Member (τ :: τs) τ
  | there {σ τ τs} : Member τs τ → Member (σ :: τs) τ
  deriving DecidableEq, Repr

namespace Values

/-- The value of a member. -/
def get : {τs : List Ty} → Member τs τ → Values τs → τ.denote
  | _, .here, (x, _) => x
  | _, .there m, (_, xs) => get m xs

/-- The values with one member's replaced. -/
def set : {τs : List Ty} → Member τs τ → Values τs → τ.denote → Values τs
  | _, .here, (_, xs), v => (v, xs)
  | _, .there m, (x, xs), v => (x, set m xs v)

end Values

namespace Member

/-- The position of a member, from 0. -/
def index : Member τs τ → Nat
  | .here => 0
  | .there m => m.index + 1

/-- A value of an alternative of a sum as a value of the sum: a member
selects an alternative as it selects a member of a tuple. -/
def inj : {τs : List Ty} → Member τs τ → τ.denote → Choice τs
  | [_], .here, x => x
  | _ :: _ :: _, .here, x => .inl x
  | _ :: _ :: _, .there m, x => .inr (inj m x)
  | [_], .there m, _ => nomatch m

end Member
end Omegyu
