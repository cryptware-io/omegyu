/-!
# Indexing a byte string by shifts

The least significant byte has index zero. Keep the length alongside
the number to recover any trailing zeros. This encoding is internal to
Lean proofs. PUSH operands and ABI words still use big-endian order.

A seven-bit stride broke `byte_pack`. Dropping seven bits broke
`drop_byte` and `unpack_pack`. Adding a trailing zero broke `bytes_pack`.
-/

namespace Omegyu.LittleEndian

def pack (bytes : List UInt8) : Nat :=
  bytes.foldr (fun b acc => b.toNat + 256 * acc) 0

def byte (data i : Nat) : Nat := (data >>> (8 * i)) % 256

private theorem drop_byte (b : UInt8) (n : Nat) :
    (b.toNat + 256 * n) >>> 8 = n := by
  rw [Nat.shiftRight_eq_div_pow, show 2 ^ 8 = 256 by rfl,
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt b.toNat_lt, Nat.zero_add]

theorem byte_pack (bytes : List UInt8) (i : Nat) :
    byte (pack bytes) i = (bytes[i]?.getD 0).toNat := by
  induction bytes generalizing i with
  | nil => simp [byte, pack]
  | cons b bs ih =>
    change byte (b.toNat + 256 * pack bs) i = _
    cases i with
    | zero =>
      simp [byte, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.toNat_lt]
    | succ i =>
      simp only [byte, show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add,
        drop_byte b (pack bs), List.getElem?_cons_succ]
      exact ih i

private def unpack : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat x :: unpack n (x >>> 8)

def bytes (size data : Nat) : ByteArray := ⟨⟨unpack size data⟩⟩

private theorem unpack_pack (bs : List UInt8) : unpack bs.length (pack bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change unpack (bs.length + 1) (b.toNat + 256 * pack bs) = _
    rw [unpack, drop_byte, ih]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.toNat_lt]

theorem bytes_pack (b : ByteArray) : bytes b.size (pack b.data.toList) = b := by
  unfold bytes
  rw [show b.size = b.data.toList.length by simp, unpack_pack]

end Omegyu.LittleEndian
