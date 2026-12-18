/-!
# SHA-256 and RIPEMD-160

Both digests process 512-bit blocks and append the original bit length
in a 64-bit field. The two algorithms use opposite byte orders.
-/

namespace Omegyu.Digest

private inductive Endian where
  | big | little

private def Endian.index (e : Endian) (width i : Nat) : Nat :=
  match e with
  | .little => i
  | .big => width - 1 - i

private def blocks (order : Endian) (input : ByteArray) (initial : Array UInt32)
    (compress : Array UInt32 → Array UInt32 → Array UInt32) : ByteArray := Id.run do
  let mut padded := input.push 128
  for _ in [:(119 - input.size % 64) % 64] do padded := padded.push 0
  for i in [:8] do
    padded := padded.push ((input.size * 8) >>> (8 * order.index 8 i)).toUInt8
  let mut state := initial
  for start in [0:padded.size:64] do
    let mut block := Array.emptyWithCapacity 64
    for i in [:16] do
      let mut word : UInt32 := 0
      for j in [:4] do
        let b := padded[start + 4*i + order.index 4 (3-j)]!
        word := (word <<< 8) ||| b.toUInt32
      block := block.push word
    state := compress state block
  let mut output := ByteArray.emptyWithCapacity (4 * state.size)
  for w in state do
    for i in [:4] do
      output := output.push (w >>> (8 * order.index 4 i).toUInt32).toUInt8
  return output

namespace Sha256

-- FIPS 180-4, sections 4.2.2 and 6.2.2.
private def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 ]

@[inline] private def r (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

private def compress (s block : Array UInt32) : Array UInt32 := Id.run do
  let mut w := block
  for i in [16:64] do
    let x := w[i-15]!
    let y := w[i-2]!
    let lo := r x 7 ^^^ r x 18 ^^^ (x >>> 3)
    let hi := r y 17 ^^^ r y 19 ^^^ (y >>> 10)
    w := w.push (w[i-16]! + lo + w[i-7]! + hi)
  let mut a := s[0]!
  let mut b := s[1]!
  let mut c := s[2]!
  let mut d := s[3]!
  let mut e := s[4]!
  let mut f := s[5]!
  let mut g := s[6]!
  let mut h := s[7]!
  for i in [:64] do
    let choose := (e &&& f) ^^^ (~~~e &&& g)
    let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t := h + (r e 6 ^^^ r e 11 ^^^ r e 25) + choose + constants[i]! + w[i]!
    let u := (r a 2 ^^^ r a 13 ^^^ r a 22) + majority
    h := g
    g := f
    f := e
    e := d + t
    d := c
    c := b
    b := a
    a := t + u
  return Array.zipWith (· + ·) s #[a,b,c,d,e,f,g,h]

end Sha256

def sha256 (input : ByteArray) : ByteArray :=
  blocks .big input #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19] Sha256.compress

namespace Ripemd160

-- Message permutations and rotations from the RIPEMD-160 specification.
private structure Line where
  order : Array Nat
  shift : Array UInt32
  add : Array UInt32
  reverse : Bool

private def left : Line := ⟨#[
  0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
  7,4,13,1,10,6,15,3,12,0,9,5,2,14,11,8,
  3,10,14,4,9,15,8,1,2,7,0,6,13,11,5,12,
  1,9,11,10,0,8,12,4,13,3,7,15,14,5,6,2,
  4,0,5,9,7,12,2,10,14,1,3,8,11,6,15,13 ], #[
  11,14,15,12,5,8,7,9,11,13,14,15,6,7,9,8,
  7,6,8,13,11,9,7,15,7,12,15,9,11,7,13,12,
  11,13,6,7,14,9,13,15,14,8,13,6,5,12,7,5,
  11,12,14,15,14,15,9,8,9,14,5,6,8,6,5,12,
  9,15,5,11,6,8,13,12,5,12,13,14,11,8,5,6 ],
  #[0,0x5a827999,0x6ed9eba1,0x8f1bbcdc,0xa953fd4e], false⟩

private def right : Line := ⟨#[
  5,14,7,0,9,2,11,4,13,6,15,8,1,10,3,12,
  6,11,3,7,0,13,5,10,14,15,8,12,4,9,1,2,
  15,5,1,3,7,14,6,9,11,8,12,2,10,0,4,13,
  8,6,4,1,3,11,15,0,5,12,2,13,9,7,10,14,
  12,15,10,4,1,5,8,7,6,2,13,14,0,3,9,11 ], #[
  8,9,9,11,13,15,15,5,7,7,8,11,14,14,12,6,
  9,13,15,7,12,8,9,11,7,7,12,7,6,15,13,11,
  9,7,15,11,8,6,6,14,12,13,5,14,13,13,7,5,
  15,5,8,11,14,14,6,14,6,9,12,9,12,5,15,8,
  8,5,12,9,12,5,14,6,8,13,6,5,15,13,11,11 ],
  #[0x50a28be6,0x5c4dd124,0x6d703ef3,0x7a6d76e9,0], true⟩

private def mix (round : Nat) (x y z : UInt32) : UInt32 :=
  match round with
  | 0 => x ^^^ y ^^^ z
  | 1 => (x &&& y) ||| (~~~x &&& z)
  | 2 => (x ||| ~~~y) ^^^ z
  | 3 => (x &&& z) ||| (y &&& ~~~z)
  | _ => x ^^^ (y ||| ~~~z)

private def rol (x n : UInt32) : UInt32 := x <<< n ||| x >>> (32-n)

private def Line.run (line : Line) (s block : Array UInt32) : Array UInt32 := Id.run do
  let mut a := s[0]!
  let mut b := s[1]!
  let mut c := s[2]!
  let mut d := s[3]!
  let mut e := s[4]!
  for i in [:80] do
    let j := i / 16
    let f := mix (if line.reverse then 4-j else j) b c d
    let t := rol (a + f + block[line.order[i]!]! + line.add[j]!) line.shift[i]! + e
    a := e
    e := d
    d := rol c 10
    c := b
    b := t
  return #[a,b,c,d,e]

private def compress (s block : Array UInt32) : Array UInt32 :=
  let l := left.run s block
  let r := right.run s block
  Array.ofFn fun (i : Fin 5) => s[(i.val+1)%5]! + l[(i.val+2)%5]! + r[(i.val+3)%5]!

end Ripemd160

def ripemd160 (input : ByteArray) : ByteArray :=
  blocks .little input #[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0] Ripemd160.compress

end Omegyu.Digest
