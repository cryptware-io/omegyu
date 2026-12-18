/-!
# Keccak-256

The hash Ethereum uses for selectors, event topics and storage slots: the
Keccak sponge with a rate of 136 bytes and the original `0x01` padding
(not SHA-3's `0x06`).
-/

namespace Omegyu.Keccak

private def roundConstants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A,
  0x8000000080008000, 0x000000000000808B, 0x0000000080000001,
  0x8000000080008081, 0x8000000000008009, 0x000000000000008A,
  0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
  0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
  0x000000000000800A, 0x800000008000000A, 0x8000000080008081,
  0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Five adjacent lanes. Keeping the rows explicit avoids building and
indexing a succession of arrays during kernel reduction. -/
private structure Row where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64

private structure Lanes where
  u : Row
  v : Row
  w : Row
  x : Row
  y : Row

private def rotl (x n : UInt64) : UInt64 :=
  x <<< n ||| x >>> (64 - n)

private def chi (a b c d e : UInt64) (constant : UInt64 := 0) : Row :=
  ⟨a ^^^ (~~~ b &&& c) ^^^ constant, b ^^^ (~~~ c &&& d), c ^^^ (~~~ d &&& e),
    d ^^^ (~~~ e &&& a), e ^^^ (~~~ a &&& b)⟩

private def round (s : Lanes) (constant : UInt64) : Lanes :=
  -- θ mixes the parity of the two neighboring columns into each lane.
  let a := s.u.a ^^^ s.v.a ^^^ s.w.a ^^^ s.x.a ^^^ s.y.a
  let b := s.u.b ^^^ s.v.b ^^^ s.w.b ^^^ s.x.b ^^^ s.y.b
  let c := s.u.c ^^^ s.v.c ^^^ s.w.c ^^^ s.x.c ^^^ s.y.c
  let d := s.u.d ^^^ s.v.d ^^^ s.w.d ^^^ s.x.d ^^^ s.y.d
  let e := s.u.e ^^^ s.v.e ^^^ s.w.e ^^^ s.x.e ^^^ s.y.e
  let p := e ^^^ rotl b 1
  let q := a ^^^ rotl c 1
  let r := b ^^^ rotl d 1
  let t := c ^^^ rotl e 1
  let z := d ^^^ rotl a 1
  -- ρ and π send (i,j) to (j,2i+3j mod 5). Each call reads one output
  -- row in that order. Only the first row receives the ι constant.
  ⟨chi (s.u.a ^^^ p) (rotl (s.v.b ^^^ q) 44) (rotl (s.w.c ^^^ r) 43)
      (rotl (s.x.d ^^^ t) 21) (rotl (s.y.e ^^^ z) 14) constant,
    chi (rotl (s.u.d ^^^ t) 28) (rotl (s.v.e ^^^ z) 20) (rotl (s.w.a ^^^ p) 3)
      (rotl (s.x.b ^^^ q) 45) (rotl (s.y.c ^^^ r) 61),
    chi (rotl (s.u.b ^^^ q) 1) (rotl (s.v.c ^^^ r) 6) (rotl (s.w.d ^^^ t) 25)
      (rotl (s.x.e ^^^ z) 8) (rotl (s.y.a ^^^ p) 18),
    chi (rotl (s.u.e ^^^ z) 27) (rotl (s.v.a ^^^ p) 36) (rotl (s.w.b ^^^ q) 10)
      (rotl (s.x.c ^^^ r) 15) (rotl (s.y.d ^^^ t) 56),
    chi (rotl (s.u.c ^^^ r) 62) (rotl (s.v.d ^^^ t) 55) (rotl (s.w.e ^^^ z) 39)
      (rotl (s.x.a ^^^ p) 41) (rotl (s.y.b ^^^ q) 2)⟩

private def permute (a : Array UInt64) : Array UInt64 :=
  let row (i : Nat) : Row := ⟨a[i]!, a[i + 1]!, a[i + 2]!, a[i + 3]!, a[i + 4]!⟩
  let s := roundConstants.foldl round ⟨row 0, row 5, row 10, row 15, row 20⟩
  #[s.u.a, s.u.b, s.u.c, s.u.d, s.u.e,
    s.v.a, s.v.b, s.v.c, s.v.d, s.v.e,
    s.w.a, s.w.b, s.w.c, s.w.d, s.w.e,
    s.x.a, s.x.b, s.x.c, s.x.d, s.x.e,
    s.y.a, s.y.b, s.y.c, s.y.d, s.y.e]

private def rate : Nat := 136

/-- Adds a byte into the state at a position of the rate. -/
private def absorb (a : Array UInt64) (position : Nat) (byte : UInt8) : Array UInt64 :=
  let lane := position / 8
  a.set! lane (a[lane]! ^^^ (byte.toUInt64 <<< (8 * (position % 8)).toUInt64))

/-- The 32-byte digest of a byte string. -/
def hash (input : ByteArray) : ByteArray := Id.run do
  let mut a : Array UInt64 := Array.replicate 25 0
  let mut position := 0
  for byte in input do
    a := absorb a position byte
    position := position + 1
    if position == rate then
      a := permute a
      position := 0
  a := absorb a position 0x01
  a := absorb a (rate - 1) 0x80
  a := permute a
  let mut out := ByteArray.empty
  for i in [0:32] do
    out := out.push (a[i / 8]! >>> (8 * (i % 8)).toUInt64).toUInt8
  return out

end Omegyu.Keccak
