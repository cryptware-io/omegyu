import Omegyu.Compile.Law.Codec.Source
import Omegyu.Compile.Law.Lower.Bytes
import Omegyu.Logic.Bytes

/-!
# Byte strings in words

`wordOf D a`: the word of the 32 bytes of `D` from `a`, which call data
(`dataWord_wordOf`) and memory (`loadWord_wordOf`) read.  `pack_iff`: the
words of a byte string's bytes from `a` are those `D` holds there exactly
when the bytes after it up to a whole word are zeros.  `padding_iff`: the
code's check of those bytes, a shift of the word after the string, holds
exactly then.
-/

namespace Omegyu.Compile.Codec

/-- The word of the 32 bytes from an address. -/
def wordOf (D : Nat → UInt8) (a : Nat) : U256 :=
  BitVec.ofNat 256 (Bytes.toNat ((List.range 32).map fun i => D (a + i)))

/-- `n` bytes from an address. -/
def bytesOf (D : Nat → UInt8) (a n : Nat) : List UInt8 := (List.range n).map fun i => D (a + i)

@[simp] theorem length_bytesOf (D : Nat → UInt8) (a n : Nat) : (bytesOf D a n).length = n := by
  simp [bytesOf]

/-- The bytes of call data, zeros past its end. -/
def dataByte (data : ByteArray) (i : Nat) : UInt8 := data.data.toList.getD i 0

theorem dataWord_wordOf (data : ByteArray) (a : Nat) :
    dataWord data a = wordOf (dataByte data) a := by
  rw [dataWord, ofBytes_slicePadded, Bytes.toWord, wordOf]
  simp only [dataByte, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem loadWord_wordOf (M : Ir.Memory) (a : Nat) : M.loadWord a = wordOf M a := by
  rw [Ir.Memory.loadWord, U256.ofBytes_eq, Ir.Memory.toList_read, wordOf]
  congr 2

/-- The bytes of the word of 32 bytes are those bytes. -/
theorem ofWord_wordOf (D : Nat → UInt8) (a : Nat) :
    Bytes.ofWord (wordOf D a) = bytesOf D a 32 :=
  Bytes.ofWord_ofNat_toNat _ (by simp)

/-- Two words of bytes are equal exactly when their bytes are. -/
theorem wordOf_eq_iff (D D' : Nat → UInt8) (a a' : Nat) :
    wordOf D a = wordOf D' a' ↔ ∀ i < 32, D (a + i) = D' (a' + i) := by
  constructor
  · intro same i lt
    have := congrArg Bytes.ofWord same
    rw [ofWord_wordOf, ofWord_wordOf] at this
    have := congrArg (·[i]?) this
    simpa [bytesOf, List.getElem?_map, List.getElem?_range lt] using this
  · intro same
    simp only [wordOf]
    congr 2
    exact List.map_congr_left fun i mem => same i (List.mem_range.mp mem)

/-- Bytes up to an end, zeros from there. -/
def cut (D : Nat → UInt8) (e : Nat) (x : Nat) : UInt8 := if x < e then D x else 0

/-- A byte string's words are the words of its bytes, zeros after it. -/
theorem pack_bytesOf (D : Nat → UInt8) (a L : Nat) :
    Bytes.pack (bytesOf D a L) =
      (List.range ((L + 31) / 32)).map fun j => wordOf (cut D (a + L)) (a + 32 * j) := by
  simp only [Bytes.pack, length_bytesOf, Bytes.toWord, wordOf]
  apply List.map_congr_left
  intro j _
  congr 2
  apply List.map_congr_left
  intro i mem
  simp only [List.mem_range] at mem
  simp only [bytesOf, cut, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map]
  by_cases inside : 32 * j + i < L
  · simp [inside, Nat.add_assoc]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, Option.getD_none]
    rw [ite_eq_right (by omega)]

/-- The words of a byte string's `L` bytes from `a` are the words there
exactly when the bytes after them up to a whole word are zeros. -/
theorem pack_iff (D : Nat → UInt8) (a L : Nat) :
    Bytes.pack (bytesOf D a L) = (List.range ((L + 31) / 32)).map (fun j => wordOf D (a + 32 * j))
      ↔ ∀ i, L ≤ i → i < 32 * ((L + 31) / 32) → D (a + i) = 0 := by
  rw [pack_bytesOf]
  constructor
  · intro same i low high
    have := congrArg (·[i / 32]?) same
    simp only [List.getElem?_map, List.getElem?_range (show i / 32 < (L + 31) / 32 by omega),
      Option.map_some, Option.some.injEq] at this
    have byte := (wordOf_eq_iff _ _ _ _).mp this (i % 32) (Nat.mod_lt _ (by decide))
    rw [show a + 32 * (i / 32) + i % 32 = a + i by omega] at byte
    simp only [cut, show ¬ a + i < a + L by omega, ↓reduceIte] at byte
    exact byte.symm
  · intro zeros
    apply List.map_congr_left
    intro j mem
    simp only [List.mem_range] at mem
    refine (wordOf_eq_iff _ _ _ _).mpr fun i lt => ?_
    simp only [cut]
    split
    · rfl
    · rw [show a + 32 * j + i = a + (32 * j + i) by omega]
      exact (zeros _ (by omega) (by omega)).symm

/-- Bytes denote zero exactly when each is zero. -/
theorem toNat_eq_zero : (bs : List UInt8) → Bytes.toNat bs = 0 ↔ ∀ b ∈ bs, b = 0
  | [] => by simp [Bytes.toNat]
  | b :: bs => by
    rw [Bytes.toNat_cons, List.forall_mem_cons, ← toNat_eq_zero bs]
    have pos : 0 < 256 ^ bs.length := Nat.pow_pos (by decide)
    constructor
    · intro zero
      have hb : b.toNat * 256 ^ bs.length = 0 := by omega
      refine ⟨?_, by omega⟩
      rcases Nat.mul_eq_zero.mp hb with h | h
      · exact UInt8.toNat_inj.mp h
      · omega
    · rintro ⟨rfl, rest⟩
      simp [rest]

/-- The number of bytes after `L` up to a whole word. -/
def padOf (L : Nat) : Nat := (32 - L % 32) % 32

theorem padOf_add (L : Nat) : L + padOf L = 32 * ((L + 31) / 32) := by
  unfold padOf; omega

/-- The high `p` bytes of a word of bytes, shifted down, are zero exactly
when those bytes are. -/
theorem shr_wordOf (D : Nat → UInt8) (a p : Nat) (le : p ≤ 32) :
    wordOf D a >>> (256 - 8 * p) = 0 ↔ ∀ i < p, D (a + i) = 0 := by
  have split : (List.range 32).map (fun i => D (a + i)) =
      bytesOf D a p ++ bytesOf D (a + p) (32 - p) := by
    apply List.ext_getElem (by simp; omega)
    intro i h₁ _
    simp only [List.length_map, List.length_range] at h₁
    by_cases lt : i < p
    · rw [List.getElem_append_left (by simpa using lt)]
      simp [bytesOf]
    · rw [List.getElem_append_right (by simpa using lt)]
      simp [bytesOf, Nat.add_assoc, show p + (i - p) = i by omega]
  have rest := Bytes.toNat_lt (bytesOf D (a + p) (32 - p))
  have whole := Bytes.toNat_lt ((List.range 32).map fun i => D (a + i))
  simp only [length_bytesOf, List.length_map, List.length_range] at rest whole
  have pow : (256 : Nat) ^ (32 - p) = 2 ^ (256 - 8 * p) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; congr 1; omega
  have small : Bytes.toNat ((List.range 32).map fun i => D (a + i)) < 2 ^ 256 := by
    rwa [show (256 : Nat) ^ 32 = 2 ^ 256 by decide] at whole
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, wordOf, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow, split, Bytes.toNat_append,
    length_bytesOf, pow, Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (pow ▸ rest), Nat.add_zero, show (0 : U256).toNat = 0 from rfl,
    toNat_eq_zero]
  simp only [bytesOf, List.mem_map, List.mem_range, forall_exists_index, and_imp]
  constructor
  · intro all i lt
    exact all _ i lt rfl
  · rintro all _ i lt rfl
    exact all i lt

end Omegyu.Compile.Codec
