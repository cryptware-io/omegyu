/-!
# BLAKE2b compression

RFC 7693's F function with the caller-supplied round count from EIP-152.
Only the four-byte round count is big-endian.
-/

namespace Omegyu.Blake2

private def iv : Array UInt64 := #[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179 ]

private def sigma : Array (Array Nat) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  #[14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3],
  #[11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4],
  #[7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8],
  #[9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13],
  #[2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9],
  #[12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11],
  #[13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10],
  #[6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5],
  #[10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0] ]

private def rot (x n : UInt64) := x >>> n ||| x <<< (64 - n)

private def mix (v : Array UInt64) (i j k l : Nat) (x y : UInt64) : Array UInt64 :=
  let a := v[i]! + v[j]! + x
  let d := rot (v[l]! ^^^ a) 32
  let c := v[k]! + d
  let b := rot (v[j]! ^^^ c) 24
  let a := a + b + y
  let d := rot (d ^^^ a) 16
  let c := c + d
  let b := rot (b ^^^ c) 63
  (((v.set! i a).set! j b).set! k c).set! l d

private def word (input : ByteArray) (offset : Nat) : UInt64 := Id.run do
  let mut x : UInt64 := 0
  for i in [:8] do x := (x <<< 8) ||| input[offset + 7 - i]!.toUInt64
  return x

def compress (input : ByteArray) : Option ByteArray := do
  guard (input.size == 213 && input[212]! ≤ 1)
  let rounds := (input.extract 0 4).foldl (fun n b => n * 256 + b.toNat) 0
  let h := Array.ofFn fun i : Fin 8 => word input (4 + 8 * i.val)
  let m := Array.ofFn fun i : Fin 16 => word input (68 + 8 * i.val)
  let mut v := h ++ iv
  v := v.set! 12 (v[12]! ^^^ word input 196)
  v := v.set! 13 (v[13]! ^^^ word input 204)
  if input[212]! == 1 then v := v.set! 14 (~~~v[14]!)
  for round in [:rounds] do
    let s := sigma[round % 10]!
    for j in [:4] do
      v := mix v j (4+j) (8+j) (12+j) m[s[2*j]!]! m[s[2*j+1]!]!
    for j in [:4] do
      v := mix v j (4+(j+1)%4) (8+(j+2)%4) (12+(j+3)%4) m[s[8+2*j]!]! m[s[9+2*j]!]!
  let mut out := ByteArray.emptyWithCapacity 64
  for i in [:8] do
    let x := h[i]! ^^^ v[i]! ^^^ v[i+8]!
    for j in [:8] do out := out.push (x >>> (8*j).toUInt64).toUInt8
  return out

end Omegyu.Blake2
