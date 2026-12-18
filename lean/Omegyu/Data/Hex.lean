/-!
# Hexadecimal text

Bytes as lower-case hexadecimal digits, as Ethereum tools print them.
-/

namespace Omegyu.Hex

private def digit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

/-- The digits of a byte string, two per byte, without a prefix. -/
def encode (bytes : ByteArray) : String :=
  bytes.foldl (fun s b => (s.push (digit (b >>> 4))).push (digit (b &&& 15))) ""

private def value (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87).toUInt8
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55).toUInt8
  else none

/-- The bytes a string of digits denotes, with or without the `0x` prefix.
`none` for an odd number of digits or a character that is not a digit. -/
def decode (text : String) : Option ByteArray :=
  let digits := match text.toList with
    | '0' :: 'x' :: rest => rest
    | all => all
  let rec go : List Char → ByteArray → Option ByteArray
    | [], acc => some acc
    | [_], _ => none
    | hi :: lo :: rest, acc => do
      let h ← value hi
      let l ← value lo
      go rest (acc.push (h <<< 4 ||| l))
  go digits ByteArray.empty

end Omegyu.Hex
