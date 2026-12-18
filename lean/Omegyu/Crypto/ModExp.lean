/-!
# Arbitrary-width modular exponentiation

Read big-endian operands with virtual trailing zeros. Process the exponent
a byte at a time. The length fields and the gas check belong to the fork.
-/

namespace Omegyu.ModExp

private def read (input : ByteArray) (start width : Nat) : Nat :=
  let actual := input.extract start (min (start + width) input.size)
  let n := actual.foldl (fun n b => 256 * n + b.toNat) 0
  if n = 0 then 0 else n <<< (8 * (width - actual.size))

def compute (input : ByteArray) (offset baseLen expLen modLen : Nat) : ByteArray := Id.run do
  if modLen = 0 then return .empty
  let start := offset + baseLen
  let modulus := read input (start + expLen) modLen
  if modulus ≤ 1 then return ⟨Array.replicate modLen 0⟩
  let base := read input offset baseLen % modulus
  let mut value := 1
  -- A nonzero modulus implies that all earlier operands occur in full.
  for i in [start:start + expLen] do
    let byte := input[i]!
    for j in [:8] do
      value := (value * value) % modulus
      if byte.toNat.testBit (7 - j) then value := (value * base) % modulus
  let mut output := ByteArray.emptyWithCapacity modLen
  for i in [:modLen] do
    output := output.push (value >>> (8 * (modLen - 1 - i))).toUInt8
  return output

end Omegyu.ModExp
