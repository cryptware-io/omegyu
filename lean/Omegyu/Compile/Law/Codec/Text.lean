import Omegyu.Compile.Law.Codec.Pad
import Omegyu.Compile.Law.Codec.Words

/-!
# A byte string's encoding, as data holds it

`TextOk D a stop v`: the bytes `D` hold the encoding of the byte string `v`
(`Ty.bytes.encode`, its length word and its bytes up to a whole word) from
`a`, ending by `stop`.  `text_iff`: some byte string is encoded there
exactly when the length word, the encoding's end and the zeros after the
bytes are as the codec checks them; `text_unique`: it is then the bytes
after the length word.
-/

namespace Omegyu.Compile.Codec

/-- The words of a byte string `v`: its length, then its bytes. -/
theorem encode_string (v : List UInt8) :
    Ty.string.encode v = BitVec.ofNat 256 v.length :: Bytes.pack v := rfl

theorem encode_bytes (v : List UInt8) :
    Ty.bytes.encode v = BitVec.ofNat 256 v.length :: Bytes.pack v := rfl

/-- The number of words after the length word of a byte string of `L`
bytes. -/
abbrev chunks (L : Nat) : Nat := (L + 31) / 32

/-- `D` holds the encoding of `v` from `a`, ending by `stop`. -/
def TextOk (D : Nat → UInt8) (a stop : Nat) (v : List UInt8) : Prop :=
  wordsFrom (wordOf D) a (chunks v.length + 1) = BitVec.ofNat 256 v.length :: Bytes.pack v ∧
    a + 32 + 32 * chunks v.length ≤ stop

/-- The bytes of the words of bytes from an address are those bytes. -/
theorem unpack_wordsFrom (D : Nat → UInt8) (a n : Nat) :
    Bytes.unpack (wordsFrom (wordOf D) a n) = bytesOf D a (32 * n) := by
  induction n generalizing a with
  | zero => simp [wordsFrom, Bytes.unpack, bytesOf]
  | succ n ih =>
    rw [wordsFrom_succ, Bytes.unpack, List.flatMap_cons, ← Bytes.unpack, ih, ofWord_wordOf]
    apply List.ext_getElem (by simp; omega)
    intro i h₁ _
    simp only [List.length_append, length_bytesOf] at h₁
    by_cases lt : i < 32
    · rw [List.getElem_append_left (by simpa using lt)]
      simp [bytesOf]
    · rw [List.getElem_append_right (by simpa using lt)]
      simp [bytesOf, Nat.add_assoc, show 32 + (i - 32) = i by omega]

/-- The byte string whose encoding data holds is the bytes after its
length word. -/
theorem text_unique {D : Nat → UInt8} {a stop : Nat} {v : List UInt8} (small : stop < 2 ^ 64)
    (ok : TextOk D a stop v) : v = bytesOf D (a + 32) (wordOf D a).toNat := by
  obtain ⟨words, ends⟩ := ok
  rw [wordsFrom_succ] at words
  obtain ⟨length, rest⟩ := List.cons.inj words
  have short : v.length < 2 ^ 256 := by
    have : v.length ≤ 32 * chunks v.length := by unfold chunks; omega
    omega
  rw [length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short]
  have := congrArg (fun ws => (Bytes.unpack ws).take v.length) rest
  simp only [Bytes.take_unpack_pack, unpack_wordsFrom] at this
  rw [← this]
  apply List.ext_getElem (by simp)
  intro i _ h
  simp [bytesOf]

/-- Data holds the encoding of some byte string from `a`, ending by `stop`,
exactly when the length word `L` there and the end are within `stop` and
the bytes after the string up to a whole word are zeros. -/
theorem text_iff (D : Nat → UInt8) (a stop : Nat) (small : stop < 2 ^ 64) :
    (∃ v, TextOk D a stop v) ↔
      ((wordOf D a).toNat ≤ stop ∧ a + 32 + 32 * chunks (wordOf D a).toNat ≤ stop) ∧
        ∀ i < padOf (wordOf D a).toNat, D (a + 32 + (wordOf D a).toNat + i) = 0 := by
  constructor
  · rintro ⟨v, ok⟩
    have same := text_unique small ok
    obtain ⟨words, ends⟩ := ok
    have length : v.length = (wordOf D a).toNat := by rw [same]; simp
    rw [length] at words ends
    rw [wordsFrom_succ] at words
    have rest := (List.cons.inj words).2
    rw [same] at rest
    have packed := (pack_iff D (a + 32) _).mp (by rw [← rest]; rfl)
    refine ⟨⟨by unfold chunks at ends; omega, ends⟩, fun i lt => ?_⟩
    have := packed ((wordOf D a).toNat + i) (by omega)
      (by have := padOf_add (wordOf D a).toNat; omega)
    rwa [Nat.add_assoc]
  · rintro ⟨⟨_, ends⟩, zeros⟩
    refine ⟨bytesOf D (a + 32) (wordOf D a).toNat, ?_, by simpa using ends⟩
    rw [length_bytesOf, wordsFrom_succ]
    have word : BitVec.ofNat 256 (wordOf D a).toNat = wordOf D a :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf D a).isLt])
    rw [word]
    refine congrArg (List.cons (wordOf D a)) ?_
    refine ((pack_iff D (a + 32) _).mpr fun i low high => ?_).symm
    have := zeros (i - (wordOf D a).toNat) (by have := padOf_add (wordOf D a).toNat; omega)
    rwa [Nat.add_assoc, show (wordOf D a).toNat + (i - (wordOf D a).toNat) = i by omega] at this

end Omegyu.Compile.Codec
