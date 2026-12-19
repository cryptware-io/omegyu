import Omegyu.Check
import Tests.Artifact
import Omegyu.Std.Math
import Tests.Unit

/-!
# Integers wider than a word

Compiled code against the meaning on integers of 512, 768 and 1024 bits:
every call runs both and compares what they return or revert with, the
logs and the ether.  The vectors are chosen to carry and borrow across
limbs, to overflow by one, to divide by divisors of one limb and of more,
by zero, and to shift by the amounts where limbs and the width are crossed.

Known answers from outside this code: what `cast` printed for a selector,
an event's signature hash, the hash of a wide integer's limbs and the
encoding of one in a tuple with a string; `mulDiv` and a few operations of
the meaning against values worked out by hand.
-/

namespace Tests.Wide

open Omegyu Omegyu.Dsl Omegyu.Check

/-- The call data of a method at values. -/
def request (name : String) (τs : List Ty) (vs : Values τs) : ByteArray :=
  selectorBytes name τs ++ wordBytes (Values.encode τs vs)

/-- The bytes of a returned value. -/
def reply (τ : Ty) (v : τ.denote) : Ended := .returned (wordBytes (Values.encode [τ] (v, ())))

/-- A word, as digits. -/
def digits (n : Nat) : String := Hex.encode (wordBytes [BitVec.ofNat 256 n])

/-- `2 ^ 256`, the base of the limbs. -/
abbrev B : Nat := 2 ^ 256

def w512 (n : Nat) : BitVec 512 := BitVec.ofNat 512 n
def w768 (n : Nat) : BitVec 768 := BitVec.ofNat 768 n
def w1024 (n : Nat) : BitVec 1024 := BitVec.ofNat 1024 n
def word (n : Nat) : U256 := BitVec.ofNat 256 n

/-- An operation of two operands, as a method. -/
def binary (name : String) (τ σ ρ : Ty)
    (f : {V : Ty → Type} → Expr V τ → Expr V σ → Expr V ρ) : Method .unit :=
  .returning name [τ, σ] ρ fun x y => pure (f x y)

/-- An operation of one operand, as a method. -/
def unary (name : String) (τ ρ : Ty) (f : {V : Ty → Type} → Expr V τ → Expr V ρ) : Method .unit :=
  .returning name [τ] ρ fun x => pure (f x)

/-- The operations of the language on integers of `256 * (k + 2)` bits that
two of them make one of. -/
def arithmetic (k : Nat) (tag : String) : List (Method .unit) :=
  let τ : Ty := .wide k
  [ binary s!"add{tag}" τ τ τ (· + ·), binary s!"sub{tag}" τ τ τ (· - ·),
    binary s!"mul{tag}" τ τ τ (· * ·), binary s!"div{tag}" τ τ τ (· / ·),
    binary s!"mod{tag}" τ τ τ (· % ·) ]

inductive Error where
  | Unordered (x y : Val .u512)
  deriving Errors

/-- Everything else on 512 bits. -/
def more : List (Method .unit) :=
  let τ : Ty := .u512
  [ binary "wrapAdd" τ τ τ (.bin (.wide .wrapAdd)), binary "wrapSub" τ τ τ (.bin (.wide .wrapSub)),
    binary "wrapMul" τ τ τ (.bin (.wide .wrapMul)), binary "and" τ τ τ (· &&& ·),
    binary "or" τ τ τ (· ||| ·), binary "xor" τ τ τ (· ^^^ ·),
    binary "lt" τ τ .bool fun x y => x < y, binary "le" τ τ .bool fun x y => x ≤ y,
    binary "eq" τ τ .bool Expr.eq,
    binary "max" τ τ τ fun x y => if x > y then x else y,
    binary "shl" τ .u256 τ (· <<< ·), binary "shr" τ .u256 τ (· >>> ·),
    unary "not" τ τ (~~~·), unary "widen" .u256 τ Expr.widen, unary "low" τ .u256 Expr.low,
    unary "narrow" τ .u256 Expr.narrow,
    .returning "ordered" [τ, τ] .bool fun x y => do
      require x ≤ y else Error.revert (.Unordered x y)
      return x < y,
    .returning "mulDiv" [.u256, .u256, .u256] .u256 fun a b d => pure (Std.Math.mulDiv a b d),
    .returning "mulDivUp" [.u256, .u256, .u256] .u256 fun a b d =>
      pure (Std.Math.mulDivUp a b d) ]

def wide512 : Contract :=
  (Module.ofMethods (arithmetic 0 "512" ++ more)).deployed "Wide512"
    (declared := .of Empty Error)

def wide768 : Contract :=
  (Module.ofMethods (arithmetic 1 "768" ++ arithmetic 2 "1024")).deployed "Wide768"

/-! ## Kept, used as keys, emitted, in tuples and arrays -/

/-- Wide integers kept, alone and under wide keys. -/
structure State where
  big : Val .u512
  bigs : Val .u512 → Val .u512
  deriving Storable

inductive Event where
  | Moved (key : Indexed (Val .u512)) (value : Val .u512)
  deriving Events

def state : StoreOf State := Store.root _

namespace Method

def setBig : Method .unit := .procedure "setBig" [.u512] fun x => do state.big ≔ x
def getBig : Method .unit := .returning "big" [] .u512 state.big.load
def bump : Method .unit := .procedure "bump" [.u512] fun x => do state.big += x
def setBigs : Method .unit := .procedure "setBigs" [.u512, .u512] fun k v => do state.bigs[k] ≔ v
def getBigs : Method .unit := .returning "bigs" [.u512] .u512 fun k => state.bigs[k].load
def move : Method .unit := .procedure "move" [.u512, .u512] fun a b => Event.emit (.Moved a b)
def tagged : Method .unit :=
  .returning "tagged" [.string, .u512] (.tuple [.u512, .string]) fun s x => pure (x, s)
def total : Method .unit := .returning "total" [.array .u512] .u512 fun xs =>
  forRange xs.count 0 fun i sum => pure (sum + xs.item i)

end Method

def kept : Contract :=
  (Module.ofMethods [Method.setBig, Method.getBig, Method.bump, Method.setBigs, Method.getBigs,
      Method.move, Method.tagged, Method.total]).deployed "Kept512"
    (declared := .of Event Empty)

/-! ## Calls -/

/-- How a call ended on both sides, which must agree. -/
def ended (d : Deployed) (data : ByteArray) : Except String Ended := do
  let (_, r) ← Check.call d 0xa11ce data
  return r

/-- How a call that fails with Solidity's panic ends. -/
def panicked (code : Nat) : Ended := .reverted (Failure.panic code).data

/-- Calls a method of two operands of a type at each pair of numbers. -/
def pairs (d : Deployed) (name : String) (τ : Ty) (value : Nat → τ.denote)
    (vectors : List (Nat × Nat)) : Except String Unit := do
  for (x, y) in vectors do
    let _ ← ended d (request name [τ, τ] (value x, value y, ()))

/-- Pairs of 512-bit numbers: carries and borrows across the limbs, sums
and products at the width and one beyond, zero operands and divisors. -/
def vectors512 : List (Nat × Nat) :=
  [(0, 0), (1, 2), (B - 1, 1), (B, B - 1), (B * B - 1, 1), (B * B - 1, B * B - 1),
    (B + 1, B - 1), (B + 1, B), (B, B), (2 ^ 511, 2), (2 ^ 511, 1), (5 * B + 3, 2 * B + 7),
    (2 * B + 7, 5 * B + 3), (B - 1, B - 1), (123456789 * B + 987654321, 3), (B * B - 1, B),
    ((B - 1) * B, B - 1), (7, 0), (B * B - 1, 0), (3 * B, 3 * B + 1), (3 * B + 1, 3 * B)]

def arithmetic512 : Test :=
  { name := "wide: 512-bit arithmetic, bitwise and comparisons, compiled against meaning"
    check := do
      let d ← Check.deploy wide512 0xa11ce 0x7a00
      for name in ["add512", "sub512", "mul512", "div512", "mod512", "wrapAdd", "wrapSub",
          "wrapMul", "and", "or", "xor", "lt", "le", "eq", "max", "ordered"] do
        pairs d name .u512 w512 vectors512
      -- Known answers of the meaning, worked out by hand.
      expect "a carry into the high limb" (← ended d (request "add512" [.u512, .u512]
        (w512 (B - 1), w512 1, ()))) (reply .u512 (w512 B))
      expect "a sum at the width" (← ended d (request "add512" [.u512, .u512]
        (w512 (B * B - 1), w512 1, ()))) (panicked 0x11)
      expect "a borrow from the high limb" (← ended d (request "sub512" [.u512, .u512]
        (w512 B, w512 1, ()))) (reply .u512 (w512 (B - 1)))
      expect "the square of the largest limb" (← ended d (request "mul512" [.u512, .u512]
        (w512 (B - 1), w512 (B - 1), ()))) (reply .u512 (w512 ((B - 2) * B + 1)))
      expect "a product at the width" (← ended d (request "mul512" [.u512, .u512]
        (w512 B, w512 B, ()))) (panicked 0x11)
      expect "a product one below the width" (← ended d (request "mul512" [.u512, .u512]
        (w512 (B + 1), w512 (B - 1), ()))) (reply .u512 (w512 (B * B - 1)))
      expect "a division by zero" (← ended d (request "div512" [.u512, .u512]
        (w512 7, w512 0, ()))) (panicked 0x12)
      expect "out of order" (← ended d (request "ordered" [.u512, .u512]
        (w512 (B + 1), w512 B, ())))
        (.reverted (Failure.error Error.Unordered.decl [1, 1, 1, 0]).data) }

/-- Divisors of one limb, among them odd, even and the largest, and of two. -/
def divisors : List Nat :=
  [1, 2, 3, 2 ^ 255, B - 1, B - 2, 10 ^ 40, B, B + 1, B * B - 1, (B - 1) * B, 2 ^ 300 + 12345,
    2 ^ 511]

def dividends : List Nat :=
  [0, 1, B - 1, B, 2 ^ 400 + 17, 12345 * B + 6789, B * B - 1, 2 ^ 511, (B - 1) * B]

def division512 : Test :=
  { name := "wide: 512-bit quotients and remainders by one and two limbs, compiled"
    check := do
      let d ← Check.deploy wide512 0xa11ce 0x7a01
      for x in dividends do
        for y in divisors do
          for name in ["div512", "mod512"] do
            let _ ← ended d (request name [.u512, .u512] (w512 x, w512 y, ()))
      expect "a quotient by a two-limb divisor" (← ended d (request "div512" [.u512, .u512]
        (w512 (B * B - 1), w512 (B + 1), ()))) (reply .u512 (w512 (B - 1)))
      expect "a remainder by one limb" (← ended d (request "mod512" [.u512, .u512]
        (w512 (B * B - 1), w512 (B - 2), ()))) (reply .u512 (w512 3)) }

/-- Amounts that shift by nothing, by bits, by a whole limb, across it and
beyond the width. -/
def amounts : List Nat := [0, 1, 255, 256, 257, 511, 512, 513, 1000, 2 ^ 64, B - 1]

def shifts : Test :=
  { name := "wide: 512-bit shifts by every kind of amount, compiled against meaning"
    check := do
      let d ← Check.deploy wide512 0xa11ce 0x7a02
      let pattern := 0x0123456789abcdeffedcba9876543210 * (B + 1) + 0xdeadbeef
      for x in [B * B - 1, pattern, 1, 2 ^ 511, B - 1, B] do
        for s in amounts do
          for name in ["shl", "shr"] do
            let _ ← ended d (request name [.u512, .u256] (w512 x, word s, ()))
      expect "one shifted past the low limb" (← ended d (request "shl" [.u512, .u256]
        (w512 1, word 257, ()))) (reply .u512 (w512 (2 ^ 257)))
      expect "the top bit shifted to the bottom" (← ended d (request "shr" [.u512, .u256]
        (w512 (2 ^ 511), word 511, ()))) (reply .u512 (w512 1))
      expect "a shift by the width" (← ended d (request "shl" [.u512, .u256]
        (w512 (B * B - 1), word 512, ()))) (reply .u512 (w512 0)) }

def conversions : Test :=
  { name := "wide: widening, the low word, narrowing and the complement, compiled"
    check := do
      let d ← Check.deploy wide512 0xa11ce 0x7a03
      for x in [0, 1, B - 1, B, B + 5, B * B - 1, 5 * B] do
        for name in ["low", "narrow", "not"] do
          let _ ← ended d (request name [.u512] (w512 x, ()))
      for x in [0, 12345, B - 1] do
        let _ ← ended d (request "widen" [.u256] (word x, ()))
      expect "the largest word narrowed" (← ended d (request "narrow" [.u512] (w512 (B - 1), ())))
        (reply .u256 (word (B - 1)))
      expect "2^256 narrowed" (← ended d (request "narrow" [.u512] (w512 B, ())))
        (panicked 0x11)
      expect "the low word" (← ended d (request "low" [.u512] (w512 (5 * B + 7), ())))
        (reply .u256 (word 7)) }

/-- `mulDiv` against values worked out by hand: `(2^256 - 1) / 3` is 64
fives in hexadecimal, so twice it over 3 is 64 `a`s. -/
def mulDiv : Test :=
  { name := "wide: mulDiv against hand-computed values, compiled against meaning"
    check := do
      let d ← Check.deploy wide512 0xa11ce 0x7a04
      let call (a b c : Nat) : Except String Ended :=
        ended d (request "mulDiv" [.u256, .u256, .u256] (word a, word b, word c, ()))
      let fives := 0x5555555555555555555555555555555555555555555555555555555555555555
      for (a, b, c, expected) in
          [(B - 1, B - 1, B - 1, reply .u256 (word (B - 1))),
            (2 ^ 200, 2 ^ 100, 2 ^ 50, reply .u256 (word (2 ^ 250))),
            (3, 5, 2, reply .u256 (word 7)),
            (B - 1, 2, 3, reply .u256 (word (2 * fives))),
            (B - 1, B - 2, B - 1, reply .u256 (word (B - 2))),
            (B - 2, B - 1, B - 2, reply .u256 (word (B - 1))),
            (B - 1, B - 1, B - 2, panicked 0x11),
            (10 ^ 30, 10 ^ 30, 10 ^ 18, reply .u256 (word (10 ^ 42))),
            (10 ^ 50, 10 ^ 50, 10 ^ 40, reply .u256 (word (10 ^ 60))),
            (0, B - 1, 5, reply .u256 (word 0)),
            (2 ^ 255, 4, 2, panicked 0x11),
            (B - 1, B - 1, 1, panicked 0x11),
            (7, 3, 0, panicked 0x12)] do
        expect s!"mulDiv({a}, {b}, {c})" (← call a b c) expected
      -- Rounded up: 15 / 2 is 8; exact quotients stay; the least remainder
      -- adds one; the same failures.
      let callUp (a b c : Nat) : Except String Ended :=
        ended d (request "mulDivUp" [.u256, .u256, .u256] (word a, word b, word c, ()))
      for (a, b, c, expected) in
          [(3, 5, 2, reply .u256 (word 8)),
            (4, 5, 2, reply .u256 (word 10)),
            (B - 1, B - 1, B - 1, reply .u256 (word (B - 1))),
            (B - 1, 2, 3, reply .u256 (word (2 * fives))),
            (B - 2, 2, 3, reply .u256 (word (2 * fives))),
            (1, 1, B - 1, reply .u256 (word 1)),
            (2 ^ 200, 2 ^ 100, 2 ^ 50, reply .u256 (word (2 ^ 250))),
            (2 ^ 200 + 1, 2 ^ 100, 2 ^ 150, reply .u256 (word (2 ^ 150 + 1))),
            (0, B - 1, 5, reply .u256 (word 0)),
            (B - 1, B - 1, B - 2, panicked 0x11),
            (B - 1, B - 1, 1, panicked 0x11),
            (2 ^ 255, 2, 1, panicked 0x11),
            (7, 3, 0, panicked 0x12)] do
        expect s!"mulDivUp({a}, {b}, {c})" (← callUp a b c) expected }

def width768 : Test :=
  { name := "wide: 768 and 1024 bits add, subtract, multiply and divide, compiled"
    check := do
      let d ← Check.deploy wide768 0xa11ce 0x7a05
      let B3 := B * B * B
      let vectors : List (Nat × Nat) :=
        [(0, 0), (B * B - 1, 1), (B3 - 1, 1), (B3 - 1, B3 - 1), (B * B, B - 1), (B * B, B),
          (B + 1, B * B - 1), (B * B + 1, B - 1), (B3 - 1, 3), (B3 - 1, B - 1), (B3 - 1, B + 5),
          (B3 - 1, B * B + 1), (2 ^ 700 + 99, 2 ^ 600 + 1), (12345, 0), (B, B3 - 1)]
      for name in ["add768", "sub768", "mul768", "div768", "mod768"] do
        pairs d name .u768 w768 vectors
      let B4 := B3 * B
      for name in ["add1024", "sub1024", "mul1024", "div1024", "mod1024"] do
        pairs d name .u1024 w1024
          ((B4 - 1, B3 + 1) :: (B4 - 1, 1) :: (B3, B) :: (B3 - 1, B + 1) :: vectors)
      expect "a carry across two limbs" (← ended d (request "add768" [.u768, .u768]
        (w768 (B * B - 1), w768 1, ()))) (reply .u768 (w768 (B * B))) }

def storage : Test :=
  { name := "wide: a uint512 kept, used as a key, emitted and in tuples, compiled"
    check := do
      let mut d ← Check.deploy kept 0xa11ce 0x7a06
      let step (d : Deployed) (data : ByteArray) : Except String (Deployed × Ended) :=
        Check.call d 0xa11ce data
      let (d', _) ← step d (request "setBig" [.u512] (w512 (B * B - 2), ()))
      let (d', r) ← step d' (request "big" [] ())
      expect "the uint512 read back" r (reply .u512 (w512 (B * B - 2)))
      let (d', r) ← step d' (request "bump" [.u512] (w512 1, ()))
      expect "kept plus one" r (reply .unit ())
      let (d', r) ← step d' (request "bump" [.u512] (w512 1, ()))
      expect "kept plus one at the width" r (panicked 0x11)
      d := d'
      for (key, value) in [(B + 1, 7), (1, B * 3), (B * B - 1, B - 1)] do
        let (d', _) ← step d (request "setBigs" [.u512, .u512] (w512 key, w512 value, ()))
        d := d'
      for (key, value) in [(B + 1, 7), (1, B * 3), (B * B - 1, B - 1), (B, 0)] do
        let (d', r) ← step d (request "bigs" [.u512] (w512 key, ()))
        expect s!"the value under {key}" r (reply .u512 (w512 value))
        d := d'
      let (_, r) ← step d (request "move" [.u512, .u512] (w512 1, w512 (B * B - 1), ()))
      expect "emitted" r (reply .unit ())
      let hi := "hi".toUTF8.toList
      let (_, r) ← step d (request "tagged" [.string, .u512] (hi, w512 (B + 2), ()))
      expect "a tuple of a string and a uint512" r
        (reply (.tuple [.u512, .string]) (w512 (B + 2), hi, ()))
      for xs in [[], [w512 (B - 1), w512 1], [w512 (B * B - 1), w512 1]] do
        let _ ← step d (request "total" [.array .u512] (xs, ())) }

/-- What `cast` printed: `cast sig 'add512((uint256,uint256),(uint256,uint256))'`,
`cast keccak 'Moved((uint256,uint256),(uint256,uint256))'`, `cast keccak` of the words 1
and 2, and `cast abi-encode 'f(string,(uint256,uint256))' hi '(1,2)'`. -/
def wire : Test :=
  { name := "wide: a uint512 on the wire is a tuple of two uint256, as cast has it"
    check := do
      expect "the selector of add512" (Hex.encode (selectorBytes "add512" [.u512, .u512]))
        "cf16f022"
      expect "the event's hash"
        (Hex.encode (wordBytes [signatureHash "Moved" Event.Moved.decl.params]))
        "0fb05eeab1db415eb9e2816a6e7836a68431b2fce33d4cfb42a1207d0abb92ff"
      expect "the topic of an indexed uint512"
        (Hex.encode (wordBytes (Ty.u512.topic (w512 (B + 2)))))
        "e90b7bceb6e7df5418fb78d8ee546e97c83a08bbccc01a0644d599ccd2a7c2e0"
      let encoded := Values.encode [.string, .u512] ("hi".toUTF8.toList, w512 (B + 2), ())
      expect "a string and a uint512 encoded" (Hex.encode (wordBytes encoded))
        (String.join ([0x60, 1, 2, 2].map digits)
          ++ "6869000000000000000000000000000000000000000000000000000000000000")
      let word := json% { name: "", type: "uint256" }
      Artifact.expectParams wide512 [json% { name: "", type: "tuple", components: [$word, $word] }] }

def tests : List Test :=
  [arithmetic512, division512, shifts, conversions, mulDiv, width768, storage, wire]

end Tests.Wide
