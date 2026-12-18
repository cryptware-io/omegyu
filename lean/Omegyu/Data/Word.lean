/-!
# Machine words

The EVM computes on 256-bit words and names accounts by 160-bit addresses.
Both are bit vectors of Lean's library, so its lemmas and decision
procedures (`bv_decide`, `omega` through `toNat`) apply to contract proofs
unchanged.
-/

namespace Omegyu

/-- A word of the EVM. -/
abbrev U256 := BitVec 256

/-- The name of an account. -/
abbrev Address := BitVec 160

namespace U256

/-- The word a big-endian byte string denotes; bytes beyond 32 wrap. -/
def ofBytes (bytes : ByteArray) : U256 :=
  BitVec.ofNat 256 (bytes.foldl (fun n b => n * 256 + b.toNat) 0)

/-- The 32 bytes of a word, most significant first. -/
def toBytes (w : U256) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [0:32] do
    out := out.push (UInt8.ofNat (w.toNat >>> (8 * (31 - i))))
  return out

end U256

namespace Address

/-- The address in the low 160 bits of a word. -/
def ofWord (w : U256) : Address := w.truncate 160

/-- The word holding an address in its low 160 bits. -/
def toWord (a : Address) : U256 := a.zeroExtend 256

end Address

/-- The bytes `[start, start + length)` of a byte string, zero beyond its end,
as the EVM reads call data, code and memory. -/
def ByteArray.slicePadded (bytes : ByteArray) (start length : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity length
  for i in [0:length] do
    out := out.push (if h : start + i < bytes.size then bytes[start + i] else 0)
  return out

end Omegyu
