import Omegyu.Check
import Tests.Artifact
import Omegyu.Dsl.Deriving.Interface
import Omegyu.Dsl.Notation
import Tests.Unit

/-!
# Signed integers

Compiled code against the meaning on signed integers of 8, 12, 64, 128 and
256 bits: every call runs both and compares what they return or revert
with, the logs and the ether.  The operands are each width's least and
greatest values, their neighbours, -1, 0, 1 and a power of two near the
square root of the range, so that sums, differences and products overflow
by one in each direction; shifts move by 0, 1, the width less one, the
width, 256 and `2 ^ 255`.  A width of 12 bits is not whole bytes, so it is
kept by shifts rather than `signextend`.

Known answers from outside this code: Solidity 0.8's results, worked out
by hand, and what `cast` printed for selectors, an event's hash, a mapping
slot and encodings.
-/

namespace Tests.Signed

open Omegyu Omegyu.Dsl Omegyu.Check

/-- The call data of a method at values. -/
def request (name : String) (τs : List Ty) (vs : Values τs) : ByteArray :=
  selectorBytes name τs ++ wordBytes (Values.encode τs vs)

/-- The bytes of a returned value. -/
def reply (τ : Ty) (v : τ.denote) : Ended := .returned (wordBytes (Values.encode [τ] (v, ())))

/-- How a call that fails with Solidity's panic ends. -/
def panicked (code : Nat) : Ended := .reverted (Failure.panic code).data

/-- The value of a signed type of `n` bits at an integer. -/
def sv (n : Fin 257) (i : Int) : (Ty.int n).denote := BitVec.ofInt n.val i

def word (n : Nat) : U256 := BitVec.ofNat 256 n

/-- The word of an integer, modulo `2 ^ 256`. -/
def iword (i : Int) : U256 := BitVec.ofInt 256 i

def least (n : Nat) : Int := -2 ^ (n - 1)
def greatest (n : Nat) : Int := 2 ^ (n - 1) - 1

abbrev i12 : Ty := .int ⟨12, by decide⟩

/-- An operation of two operands, as a method. -/
def binary (name : String) (τ σ ρ : Ty)
    (f : {V : Ty → Type} → Expr V τ → Expr V σ → Expr V ρ) : Method .unit :=
  .returning name [τ, σ] ρ fun x y => pure (f x y)

/-- An operation of one operand, as a method. -/
def unary (name : String) (τ ρ : Ty) (f : {V : Ty → Type} → Expr V τ → Expr V ρ) : Method .unit :=
  .returning name [τ] ρ fun x => pure (f x)

/-- The operations of the language on signed integers of `n` bits. -/
def operations (n : Fin 257) : List (Method .unit) :=
  let τ : Ty := .int n
  let t := toString n.val
  [ binary s!"add{t}" τ τ τ (· + ·), binary s!"sub{t}" τ τ τ (· - ·),
    binary s!"mul{t}" τ τ τ (· * ·), binary s!"div{t}" τ τ τ (· / ·),
    binary s!"mod{t}" τ τ τ (· % ·),
    binary s!"wrapAdd{t}" τ τ τ (.bin (.signed .wrapAdd)),
    binary s!"wrapSub{t}" τ τ τ (.bin (.signed .wrapSub)),
    binary s!"wrapMul{t}" τ τ τ (.bin (.signed .wrapMul)),
    binary s!"and{t}" τ τ τ (· &&& ·), binary s!"or{t}" τ τ τ (· ||| ·),
    binary s!"xor{t}" τ τ τ (· ^^^ ·),
    binary s!"lt{t}" τ τ .bool fun x y => x < y,
    binary s!"le{t}" τ τ .bool fun x y => x ≤ y,
    binary s!"gt{t}" τ τ .bool fun x y => x > y,
    binary s!"ge{t}" τ τ .bool fun x y => x ≥ y,
    binary s!"eq{t}" τ τ .bool Expr.eq,
    unary s!"neg{t}" τ τ (-·), unary s!"not{t}" τ τ (~~~·),
    binary s!"shl{t}" τ .u256 τ (· <<< ·), binary s!"shr{t}" τ .u256 τ (· >>> ·) ]

def signed8 : Contract :=
  (Module.ofMethods (operations ⟨8, by decide⟩)).deployed "Signed8"
def signed12 : Contract :=
  (Module.ofMethods (operations ⟨12, by decide⟩)).deployed "Signed12"
def signed64 : Contract :=
  (Module.ofMethods (operations ⟨64, by decide⟩)).deployed "Signed64"
def signed128 : Contract :=
  (Module.ofMethods (operations ⟨128, by decide⟩)).deployed "Signed128"
def signed256 : Contract :=
  (Module.ofMethods (operations ⟨256, by decide⟩)).deployed "Signed256"

/-- The conversions, each between two types; a shift of a word, too. -/
def conversions : Contract :=
  (Module.ofMethods
    [ unary "toUint8" .i8 .u8 Expr.toUint, unary "toInt8" .u8 .i8 Expr.toInt,
      unary "toUint256" .i256 .u256 Expr.toUint, unary "toInt256" .u256 .i256 Expr.toInt,
      unary "widen8" .i8 .i256 Expr.resize, unary "wrap8" .i256 .i8 Expr.resize,
      unary "wrap12" .i8 i12 Expr.resize, unary "unsigned" .i8 .u256 Expr.resize,
      unary "checkedUint8" .i8 .u8 Expr.checkedUint, unary "checkedInt8" .u8 .i8 Expr.checkedInt,
      unary "checkedUint256" .i256 .u256 Expr.checkedUint,
      unary "checkedInt256" .u256 .i256 Expr.checkedInt,
      unary "narrow8" .i256 .i8 Expr.narrow, unary "narrow64" .i128 .i64 Expr.narrow,
      unary "narrow12" .i8 i12 Expr.narrow, unary "intToWord" .i8 .u256 Expr.narrow,
      unary "wordToInt8" .u256 .i8 Expr.narrow, unary "uint8ToInt" .u8 .i256 Expr.narrow,
      unary "narrowUint8" .u256 .u8 Expr.narrow, unary "narrowUint32" .u64 .u32 Expr.narrow,
      unary "toWide" .i256 .u512 Expr.narrow, unary "extend" .i8 .u512 Expr.resize,
      unary "fromWide" .u512 .i256 Expr.narrow, unary "wrapWide" .u512 .i8 Expr.resize,
      unary "wideTo8" .u512 .u8 Expr.narrow,
      binary "shlWord" .u256 .u256 .u256 (· <<< ·) ]).deployed "Conversions"

/-! ## Kept, used as keys, emitted and in arrays -/

/-- A signed integer kept, and others under signed keys. -/
structure State where
  small : Val .i8
  table : Val .i8 → Val .i256
  deriving Storable

inductive Event where
  | Shifted (key : Indexed (Val .i8)) (value : Val .i256)
  deriving Events

def state : StoreOf State := Store.root _

namespace Method

def setSmall : Method .unit := .procedure "setSmall" [.i8] fun x => do state.small ≔ x
def getSmall : Method .unit := .returning "small" [] .i8 state.small.load
def bump : Method .unit := .procedure "bump" [.i8] fun x => do state.small += x
def setTable : Method .unit := .procedure "setTable" [.i8, .i256] fun k v => do state.table[k] ≔ v
def getTable : Method .unit := .returning "table" [.i8] .i256 fun k => state.table[k].load
def shift : Method .unit := .procedure "shift" [.i8, .i256] fun a b => Event.emit (.Shifted a b)
def total : Method .unit := .returning "total" [.array .i8] .i256 fun xs =>
  forRange xs.count 0 fun i sum => pure (sum + (xs.item i).resize)
def echo : Method .unit :=
  .returning "echo" [.string, .array .i8] (.tuple [.string, .array .i8]) fun s xs =>
    pure (s, xs)

end Method

def kept : Contract :=
  (Module.ofMethods [Method.setSmall, Method.getSmall, Method.bump, Method.setTable,
      Method.getTable, Method.shift, Method.total, Method.echo]).deployed
    "KeptSigned" (declared := .of Event Empty)

/-! ## Calls -/

/-- How a call ended on both sides, which must agree. -/
def ended (d : Deployed) (data : ByteArray) : Except String Ended := do
  let (_, r) ← Check.call d 0xa11ce data
  return r

/-- Calls a method of two signed operands at each pair. -/
def pairs (d : Deployed) (name : String) (n : Fin 257) (vectors : List (Int × Int)) :
    Except String Unit := do
  for (x, y) in vectors do
    let _ ← ended d (request name [.int n, .int n] (sv n x, sv n y, ()))

/-- Each width's edges, -1, 0, 1 and `±2 ^ (n / 2)`, whose square is out
of range. -/
def values (n : Nat) : List Int :=
  let s : Int := 2 ^ (n / 2)
  [least n, least n + 1, -s, -1, 0, 1, 2, s, greatest n - 1, greatest n]

/-- Every pair of a list. -/
def square (xs : List Int) : List (Int × Int) := xs.flatMap fun x => xs.map (x, ·)

/-- The amounts a shift is tried by at a width. -/
def amounts (n : Nat) : List Nat := [0, 1, n - 1, n, n + 1, 255, 256, 2 ^ 255, 2 ^ 256 - 1]

/-- Every operation at a width, compiled against the meaning. -/
def every (contract : Contract) (n : Fin 257) (address : Address) : Except String Deployed := do
  let d ← Check.deploy contract 0xa11ce address
  let t := toString n.val
  let all := square (values n.val)
  for op in ["add", "sub", "mul", "div", "mod", "wrapAdd", "wrapSub", "wrapMul"] do
    pairs d s!"{op}{t}" n all
  let edges := square [least n.val, -1, 0, greatest n.val]
  for op in ["and", "or", "xor", "lt", "le", "gt", "ge", "eq"] do
    pairs d s!"{op}{t}" n edges
  for x in values n.val do
    for op in ["neg", "not"] do
      let _ ← ended d (request s!"{op}{t}" [.int n] (sv n x, ()))
  for x in [least n.val, -1, 1, greatest n.val] do
    for s in amounts n.val do
      for op in ["shl", "shr"] do
        let _ ← ended d (request s!"{op}{t}" [.int n, .u256] (sv n x, word s, ()))
  return d

/-- A call of an operation of two operands at a width. -/
def at2 (d : Deployed) (op : String) (n : Fin 257) (x y : Int) : Except String Ended :=
  ended d (request s!"{op}{n.val}" [.int n, .int n] (sv n x, sv n y, ()))

/-- What a call of an operation returns, as an integer of the width. -/
def gives (n : Fin 257) (i : Int) : Ended := reply (.int n) (sv n i)

/-- Sums, differences and products one beyond each end, and their
neighbours that are in range. -/
def overflowByOne (d : Deployed) (n : Fin 257) : Except String Unit := do
  let lo := least n.val
  let hi := greatest n.val
  let s : Int := 2 ^ ((n.val - 1) / 2)
  for (op, x, y, r) in
      [("add", hi, 1, none), ("add", hi, 0, some hi), ("add", lo, -1, none),
        ("add", lo, 0, some lo), ("add", lo, hi, some (-1)),
        ("sub", lo, 1, none), ("sub", lo + 1, 1, some lo), ("sub", hi, -1, none),
        ("sub", hi - 1, -1, some hi), ("sub", -1, hi, some lo), ("sub", 0, lo, none),
        ("mul", lo, -1, none), ("mul", -1, lo, none), ("mul", lo, 1, some lo),
        ("mul", s, -s * 2, if n.val % 2 = 0 then some lo else none),
        ("mul", -s, s * 2, if n.val % 2 = 0 then some lo else none),
        ("mul", s * 2, s * 2, none), ("mul", hi, 2, none), ("mul", lo, 2, none),
        ("mul", hi, -1, some (-hi)), ("mul", hi, hi, if n.val ≤ 1 then some 1 else none),
        ("div", lo, -1, none), ("div", lo, 1, some lo), ("div", hi, -1, some (-hi))] do
    expect s!"{op}{n.val}({x}, {y})" (← at2 d op n x y)
      (match r with | some r => gives n r | none => panicked 0x11)

def width8 : Test :=
  { name := "signed: every operation on int8, compiled against meaning, with known answers"
    check := do
      let n : Fin 257 := ⟨8, by decide⟩
      let d ← every signed8 n 0x5100
      overflowByOne d n
      -- Quotients round toward zero; a remainder has the dividend's sign.
      for (x, y, q, r) in [(7, 2, 3, 1), (-7, 2, -3, -1), (7, -2, -3, 1), (-7, -2, 3, -1),
          (-128, 3, -42, -2), (127, -128, 0, 127), (-128, -1, 0, 0)] do
        unless x == -128 && y == -1 do
          expect s!"{x} / {y}" (← at2 d "div" n x y) (gives n q)
        expect s!"{x} % {y}" (← at2 d "mod" n x y) (gives n r)
      expect "a quotient by zero" (← at2 d "div" n 5 0) (panicked 0x12)
      expect "a remainder by zero" (← at2 d "mod" n (-5) 0) (panicked 0x12)
      let one (op : String) (x : Int) : Except String Ended :=
        ended d (request s!"{op}8" [.i8] (sv n x, ()))
      expect "the negation of the least" (← one "neg" (-128)) (panicked 0x11)
      expect "the negation of the greatest" (← one "neg" 127) (gives n (-127))
      expect "the complement of -1" (← one "not" (-1)) (gives n 0)
      expect "the complement of the greatest" (← one "not" 127) (gives n (-128))
      let shifted (op : String) (x : Int) (s : Nat) : Except String Ended :=
        ended d (request s!"{op}8" [.i8, .u256] (sv n x, word s, ()))
      for (x, s, l, r) in [(-1, 0, -1, -1), (-1, 1, -2, -1), (-128, 1, 0, -64),
          (-1, 7, -128, -1), (-128, 7, 0, -1), (-1, 8, 0, -1), (-128, 8, 0, -1),
          (-5, 2 ^ 255, 0, -1), (5, 2 ^ 255, 0, 0), (-5, 2 ^ 256 - 1, 0, -1), (100, 1, -56, 50)] do
        expect s!"{x} << {s}" (← shifted "shl" x s) (gives n l)
        expect s!"{x} >> {s}" (← shifted "shr" x s) (gives n r)
      expect "a wrapping sum" (← at2 d "wrapAdd" n 127 1) (gives n (-128))
      expect "a wrapping difference" (← at2 d "wrapSub" n (-128) 1) (gives n 127)
      expect "a wrapping product" (← at2 d "wrapMul" n (-128) (-1)) (gives n (-128))
      expect "the least below -1" (← at2 d "lt" n (-128) (-1)) (reply .bool true)
      expect "-1 below 0" (← at2 d "lt" n (-1) 0) (reply .bool true)
      expect "0 not below -1" (← at2 d "lt" n 0 (-1)) (reply .bool false)
      expect "-1 at most -1" (← at2 d "le" n (-1) (-1)) (reply .bool true)
      expect "the greatest above the least" (← at2 d "gt" n 127 (-128)) (reply .bool true) }

def width12 : Test :=
  { name := "signed: every operation on a width of no whole bytes, compiled against meaning"
    check := do
      let n : Fin 257 := ⟨12, by decide⟩
      let d ← every signed12 n 0x5101
      overflowByOne d n }

def width64 : Test :=
  { name := "signed: every operation on int64, compiled against meaning"
    check := do
      let n : Fin 257 := ⟨64, by decide⟩
      let d ← every signed64 n 0x5102
      overflowByOne d n }

def width128 : Test :=
  { name := "signed: every operation on int128, compiled against meaning, with known answers"
    check := do
      let n : Fin 257 := ⟨128, by decide⟩
      let d ← every signed128 n 0x5103
      overflowByOne d n
      expect "2^63 * 2^63 is 2^126" (← at2 d "mul" n (2 ^ 63) (2 ^ 63)) (gives n (2 ^ 126))
      expect "2^64 * -2^63 is the least" (← at2 d "mul" n (2 ^ 64) (-2 ^ 63))
        (gives n (least 128))
      expect "2^64 * 2^63 overflows" (← at2 d "mul" n (2 ^ 64) (2 ^ 63)) (panicked 0x11) }

def width256 : Test :=
  { name := "signed: every operation on int256, compiled against meaning, with known answers"
    check := do
      let n : Fin 257 := ⟨256, by decide⟩
      let d ← every signed256 n 0x5104
      overflowByOne d n
      expect "2^128 * 2^127 overflows" (← at2 d "mul" n (2 ^ 128) (2 ^ 127)) (panicked 0x11)
      expect "2^128 * -2^127 is the least" (← at2 d "mul" n (2 ^ 128) (-2 ^ 127))
        (gives n (least 256))
      expect "-2^128 * -2^128 overflows" (← at2 d "mul" n (-2 ^ 128) (-2 ^ 128)) (panicked 0x11)
      expect "the least times -2 overflows" (← at2 d "mul" n (least 256) (-2)) (panicked 0x11)
      expect "-2 times the least overflows" (← at2 d "mul" n (-2) (least 256)) (panicked 0x11)
      expect "a product that wraps back into range"
        (← at2 d "mul" n (2 ^ 255 - 1) 3) (panicked 0x11)
      expect "-7 / 2" (← at2 d "div" n (-7) 2) (gives n (-3))
      expect "-7 % 2" (← at2 d "mod" n (-7) 2) (gives n (-1))
      expect "the least % -1" (← at2 d "mod" n (least 256) (-1)) (gives n 0)
      let shifted (op : String) (x : Int) (s : Nat) : Except String Ended :=
        ended d (request s!"{op}256" [.i256, .u256] (sv n x, word s, ()))
      expect "1 << 255" (← shifted "shl" 1 255) (gives n (least 256))
      expect "the least >> 255" (← shifted "shr" (least 256) 255) (gives n (-1))
      expect "the least >> 2^255" (← shifted "shr" (least 256) (2 ^ 255)) (gives n (-1))
      expect "-1 << 2^255" (← shifted "shl" (-1) (2 ^ 255)) (gives n 0) }

/-- A conversion at a value, and how its call ends. -/
structure Case where
  name : String
  τ : Ty
  value : τ.denote
  ended : Ended

def converted : Test :=
  { name := "signed: each conversion at its boundary, compiled against meaning"
    check := do
      let d ← Check.deploy conversions 0xa11ce 0x5105
      let n8 : Fin 257 := ⟨8, by decide⟩
      let n256 : Fin 257 := ⟨256, by decide⟩
      let B : Nat := 2 ^ 256
      let i8 (i : Int) : Ty.i8.denote := sv n8 i
      let i256 (i : Int) : Ty.i256.denote := sv n256 i
      let u8 (k : Nat) : Ty.u8.denote := BitVec.ofNat 8 k
      let u512 (k : Nat) : Ty.u512.denote := BitVec.ofNat 512 k
      let cases : List Case := [
          ⟨"toUint8", .i8, i8 (-1), reply .u8 (u8 255)⟩,
          ⟨"toUint8", .i8, i8 (-128), reply .u8 (u8 128)⟩,
          ⟨"toInt8", .u8, u8 255, reply .i8 (i8 (-1))⟩,
          ⟨"toInt8", .u8, u8 128, reply .i8 (i8 (-128))⟩,
          ⟨"toInt8", .u8, u8 127, reply .i8 (i8 127)⟩,
          ⟨"toUint256", .i256, i256 (-1), reply .u256 (word (B - 1))⟩,
          ⟨"toInt256", .u256, word (2 ^ 255), reply .i256 (i256 (least 256))⟩,
          ⟨"widen8", .i8, i8 (-128), reply .i256 (i256 (-128))⟩,
          ⟨"wrap8", .i256, i256 128, reply .i8 (i8 (-128))⟩,
          ⟨"wrap8", .i256, i256 (-129), reply .i8 (i8 127)⟩,
          ⟨"wrap8", .i256, i256 255, reply .i8 (i8 (-1))⟩,
          ⟨"wrap12", .i8, i8 (-128), reply i12 (sv ⟨12, by decide⟩ (-128))⟩,
          ⟨"unsigned", .i8, i8 (-1), reply .u256 (word (B - 1))⟩,
          ⟨"checkedUint8", .i8, i8 (-1), panicked 0x11⟩,
          ⟨"checkedUint8", .i8, i8 0, reply .u8 (u8 0)⟩,
          ⟨"checkedUint8", .i8, i8 127, reply .u8 (u8 127)⟩,
          ⟨"checkedInt8", .u8, u8 127, reply .i8 (i8 127)⟩,
          ⟨"checkedInt8", .u8, u8 128, panicked 0x11⟩,
          ⟨"checkedUint256", .i256, i256 (-1), panicked 0x11⟩,
          ⟨"checkedUint256", .i256, i256 (greatest 256), reply .u256 (word (2 ^ 255 - 1))⟩,
          ⟨"checkedInt256", .u256, word (2 ^ 255 - 1), reply .i256 (i256 (greatest 256))⟩,
          ⟨"checkedInt256", .u256, word (2 ^ 255), panicked 0x11⟩,
          ⟨"narrow8", .i256, i256 127, reply .i8 (i8 127)⟩,
          ⟨"narrow8", .i256, i256 128, panicked 0x11⟩,
          ⟨"narrow8", .i256, i256 (-128), reply .i8 (i8 (-128))⟩,
          ⟨"narrow8", .i256, i256 (-129), panicked 0x11⟩,
          ⟨"narrow8", .i256, i256 (least 256), panicked 0x11⟩,
          ⟨"narrow64", .i128, sv ⟨128, by decide⟩ (least 64),
            reply .i64 (sv ⟨64, by decide⟩ (least 64))⟩,
          ⟨"narrow64", .i128, sv ⟨128, by decide⟩ (greatest 64 + 1), panicked 0x11⟩,
          ⟨"narrow12", .i8, i8 (-128), reply i12 (sv ⟨12, by decide⟩ (-128))⟩,
          ⟨"intToWord", .i8, i8 (-1), panicked 0x11⟩,
          ⟨"intToWord", .i8, i8 127, reply .u256 (word 127)⟩,
          ⟨"wordToInt8", .u256, word 127, reply .i8 (i8 127)⟩,
          ⟨"wordToInt8", .u256, word 128, panicked 0x11⟩,
          ⟨"wordToInt8", .u256, word (B - 1), panicked 0x11⟩,
          ⟨"uint8ToInt", .u8, u8 255, reply .i256 (i256 255)⟩,
          ⟨"narrowUint8", .u256, word 255, reply .u8 (u8 255)⟩,
          ⟨"narrowUint8", .u256, word 256, panicked 0x11⟩,
          ⟨"narrowUint32", .u64, BitVec.ofNat 64 (2 ^ 32 - 1),
            reply .u32 (BitVec.ofNat 32 (2 ^ 32 - 1))⟩,
          ⟨"narrowUint32", .u64, BitVec.ofNat 64 (2 ^ 32), panicked 0x11⟩,
          ⟨"toWide", .i256, i256 (-1), panicked 0x11⟩,
          ⟨"toWide", .i256, i256 (greatest 256), reply .u512 (u512 (2 ^ 255 - 1))⟩,
          ⟨"extend", .i8, i8 (-1), reply .u512 (u512 (B * B - 1))⟩,
          ⟨"extend", .i8, i8 5, reply .u512 (u512 5)⟩,
          ⟨"fromWide", .u512, u512 (2 ^ 255 - 1), reply .i256 (i256 (greatest 256))⟩,
          ⟨"fromWide", .u512, u512 (2 ^ 255), panicked 0x11⟩,
          ⟨"fromWide", .u512, u512 B, panicked 0x11⟩,
          ⟨"wrapWide", .u512, u512 (B + 255), reply .i8 (i8 (-1))⟩,
          ⟨"wideTo8", .u512, u512 255, reply .u8 (u8 255)⟩,
          ⟨"wideTo8", .u512, u512 (B + 1), panicked 0x11⟩]
      for c in cases do
        expect s!"{c.name} at {Hex.encode (wordBytes (c.τ.encode c.value))}"
          (← ended d (request c.name [c.τ] (c.value, ()))) c.ended }

/-- A shift of a word by `2 ^ 255` is zero on both sides, without building
the shifted number: before the amount was bounded, the meaning and the
machine computed `x <<< 2 ^ 255` and the process stopped. -/
def wordShift : Test :=
  { name := "signed: a word shifted left by 2^255 and by 2^256-1 is zero on both sides"
    check := do
      let d ← Check.deploy conversions 0xa11ce 0x5106
      for s in [2 ^ 255, 2 ^ 256 - 1, 2 ^ 64, 256] do
        expect s!"1 << {s}" (← ended d (request "shlWord" [.u256, .u256] (word 1, word s, ())))
          (reply .u256 (word 0))
      expect "1 << 255" (← ended d (request "shlWord" [.u256, .u256] (word 1, word 255, ())))
        (reply .u256 (word (2 ^ 255))) }

/-- A boolean as an integer of no bits, widened to a word. -/
def noBits : Contract :=
  (Module.ofMethods [unary "noBits" .bool .u256 fun b =>
    Expr.resize (τ := .uint ⟨0, by decide⟩) (.un .boolToUint b)]).deployed "NoBits"

/-- An integer of no bits is zero: before the lowering wrote `0` for it,
`true` became the word 1, and widened it stayed 1. -/
def boolNoBits : Test :=
  { name := "signed: a boolean as an integer of no bits is zero on both sides"
    check := do
      let d ← Check.deploy noBits 0xa11ce 0x5106
      for b in [true, false] do
        expect s!"{b} as no bits" (← ended d (request "noBits" [.bool] (b, ())))
          (reply .u256 (word 0)) }

/-- A shift amount in code, of any size. -/
def amount {V : Ty → Type} (n : Nat) : Expr V .u256 := .const (BitVec.ofNat 256 n)

/-- Amounts far beyond a word's width. -/
def far {V : Ty → Type} : Expr V .u256 := amount (2 ^ 200)
def farthest {V : Ty → Type} : Expr V .u256 := amount (2 ^ 255)

/-- Shifts by amounts written in the code, far beyond a word's width. -/
def literalShifts : Contract :=
  (Module.ofMethods
    [ unary "left" .u256 .u256 fun {V} x => x <<< (far : Expr V .u256),
      unary "right" .u256 .u256 fun {V} x => x >>> (far : Expr V .u256),
      unary "rightSigned" .i256 .i256 fun {V} x => x >>> (far : Expr V .u256),
      unary "constant" .u256 .u256 fun {V} _ => (amount 1 : Expr V .u256) <<< farthest,
      unary "below" .u256 .bool fun {V} x =>
        Expr.eq (x >>> (farthest : Expr V .u256)) (amount 0),
      unary "byWidth" .u256 .u256 fun {V} x => x >>> (amount 256 : Expr V .u256) ]).deployed
    "LiteralShifts"

/-- A shift by an amount written in the code is compiled without building
the shifted number or the power: before the optimiser bounded the amount,
folding computed `1 <<< 2 ^ 255` and numbering `2 ^ (2 ^ 200)`, and the
compiler stopped. -/
def literalShift : Test :=
  { name := "signed: shifts by literal amounts beyond the width compile and are zero"
    check := do
      let d ← Check.deploy literalShifts 0xa11ce 0x510a
      let all := word (2 ^ 256 - 1)
      expect "x << 2^200" (← ended d (request "left" [.u256] (all, ()))) (reply .u256 (word 0))
      expect "x >> 2^200" (← ended d (request "right" [.u256] (all, ()))) (reply .u256 (word 0))
      expect "-1 >> 2^200, arithmetic"
        (← ended d (request "rightSigned" [.i256] (BitVec.ofInt 256 (-1), ())))
        (reply .i256 (BitVec.ofInt 256 (-1)))
      expect "1 << 2^255, both constants" (← ended d (request "constant" [.u256] (all, ())))
        (reply .u256 (word 0))
      expect "x >> 2^255 is zero" (← ended d (request "below" [.u256] (all, ())))
        (reply .bool true)
      expect "x >> 256" (← ended d (request "byWidth" [.u256] (all, ()))) (reply .u256 (word 0)) }

/-- Words that are not the sign extension of their low bits are refused on
both sides; the sign extension of the same bits is read. -/
def refused : Test :=
  { name := "signed: a word that is not sign-extended is refused on both sides"
    check := do
      let d ← Check.deploy signed8 0xa11ce 0x5107
      let raw (ws : List U256) : Except String Ended :=
        ended d (Check.calldata "add8" [.i8, .i8] ws)
      expect "0x80 as an int8" (← raw [word 0x80, word 1]) (.reverted .empty)
      expect "0xff as an int8" (← raw [word 1, word 0xff]) (.reverted .empty)
      expect "-129 as an int8" (← raw [iword (-129), word 1]) (.reverted .empty)
      expect "2^255 as an int8" (← raw [word (2 ^ 255), word 1]) (.reverted .empty)
      expect "-128 sign-extended" (← raw [iword (-128), word 1]) (gives ⟨8, by decide⟩ (-127))
      let d ← Check.deploy signed12 0xa11ce 0x5108
      expect "0x800 as a 12-bit integer"
        (← ended d (Check.calldata "add12" [i12, i12] [word 0x800, word 0])) (.reverted .empty)
      expect "-2048 sign-extended"
        (← ended d (Check.calldata "add12" [i12, i12] [iword (-2048), word 1]))
        (gives ⟨12, by decide⟩ (-2047)) }

/-- A callee that answers a word as it is given. -/
def source : Contract :=
  (Module.ofMethods [.returning "raw" [.u256] .u256 fun x => pure x]).deployed "Source"

/-- The callee, read as answering an int8. -/
structure IRaw where
  /-- The word, as an int8. -/
  raw (x : U256) : Call (Val .i8)
  deriving Interface

/-- Reads what the callee at account 1 answers as an int8. -/
def read : Method .unit := .returning "read" [.u256] .i8 fun x => (IRaw.Handle.mk 1).raw x

def reader : Contract := (Module.ofMethods [read]).deployed "Reader"

def returned : Test :=
  { name := "signed: an answer that is not sign-extended is refused on both sides"
    check := do
      let sender : Address := 0xa11ce
      let net ← Net.new.deploy source sender 1 ()
      let net ← net.deploy reader sender 0x5109 ()
      let (net, r) ← net.send sender 0x5109 read.sig [iword (-128)]
      expect "-128 answered" r (gives ⟨8, by decide⟩ (-128))
      let (net, r) ← net.send sender 0x5109 read.sig [word 0x80]
      unless r matches .reverted _ do throw s!"0x80 answered as an int8: {r}"
      let (_, r) ← net.send sender 0x5109 read.sig [iword (-129)]
      unless r matches .reverted _ do throw s!"-129 answered as an int8: {r}" }

def storage : Test :=
  { name := "signed: an int8 kept, used as a key, emitted and in arrays, compiled"
    check := do
      let n8 : Fin 257 := ⟨8, by decide⟩
      let n256 : Fin 257 := ⟨256, by decide⟩
      let d ← Check.deploy kept 0xa11ce 0x510a
      let step (d : Deployed) (data : ByteArray) : Except String (Deployed × Ended) :=
        Check.call d 0xa11ce data
      let (d, _) ← step d (request "setSmall" [.i8] (sv n8 (-100), ()))
      let (d, r) ← step d (request "small" [] ())
      expect "the int8 read back" r (gives n8 (-100))
      expect "its word, sign-extended" (d.world.sload d.address (BitVec.ofNat 256 (Layout.namespaceSlot (Named.name State)))) (iword (-100))
      let (d, r) ← step d (request "bump" [.i8] (sv n8 (-28), ()))
      expect "kept minus 28" r (reply .unit ())
      let (d, r) ← step d (request "bump" [.i8] (sv n8 (-1), ()))
      expect "kept minus one below the least" r (panicked 0x11)
      let (d, r) ← step d (request "small" [] ())
      expect "the least kept" r (gives n8 (-128))
      let mut d := d
      for (key, value) in [(-1, least 256), (0, 5), (-128, -7), (127, greatest 256)] do
        let (d', _) ← step d (request "setTable" [.i8, .i256] (sv n8 key, sv n256 value, ()))
        d := d'
      for (key, value) in [(-1, least 256), (0, 5), (-128, -7), (127, greatest 256), (1, 0)] do
        let (d', r) ← step d (request "table" [.i8] (sv n8 key, ()))
        expect s!"the value under {key}" r (gives n256 value)
        d := d'
      -- Foundry's `cast index int8` with the ERC-7201 base plus one.
      expect "the slot of the key -1"
        (d.world.sload d.address
          0x08b65d05d257fb05726c5f38952811aec6ef499d5c81d3c28dde1f4815398731)
        (iword (least 256))
      expect "the slot of the key -128"
        (d.world.sload d.address
          0xc8b0470976cc6f1f3c89581e9af27e6caacb8922d5de809666c20e264fa64b45)
        (iword (-7))
      let (_, r) ← step d (request "shift" [.i8, .i256] (sv n8 (-1), sv n256 (-5), ()))
      expect "emitted" r (reply .unit ())
      let xs : List Ty.i8.denote := [sv n8 (-1), sv n8 2, sv n8 (-128)]
      let (_, r) ← step d (request "total" [.array .i8] (xs, ()))
      expect "the sum of an int8 array" r (gives n256 (-127))
      let hi := "hi".toUTF8.toList
      let (_, r) ← step d (request "echo" [.string, .array .i8] (hi, xs, ()))
      expect "a string and an int8 array echoed" r
        (reply (.tuple [.string, .array .i8]) (hi, xs, ())) }

/-- What `cast` printed: `cast sig 'add8(int8,int8)'` and `'add256(int256,int256)'`,
`cast keccak 'Shifted(int8,int256)'`, and `cast abi-encode` of `f(int8,int256)` at -1
and -5, of `f(int8,int128,int256)` at the least, the greatest and the least, and of
`f(string,int8[])` at `hi` and `[-1,2,-128]`. -/
def wire : Test :=
  { name := "signed: an int8 on the wire is sign-extended, as cast has it"
    check := do
      let n8 : Fin 257 := ⟨8, by decide⟩
      let n128 : Fin 257 := ⟨128, by decide⟩
      let n256 : Fin 257 := ⟨256, by decide⟩
      expect "the selector of add8" (Hex.encode (selectorBytes "add8" [.i8, .i8])) "d6cb72fc"
      expect "the selector of add256" (Hex.encode (selectorBytes "add256" [.i256, .i256]))
        "19374acd"
      expect "the event's hash"
        (Hex.encode (wordBytes [signatureHash "Shifted" Event.Shifted.decl.params]))
        "b6f621145023ed56960c6b65534d99078f933e9bfd30dad5f5bdf4c1c7cec361"
      expect "the topic of an indexed int8" (Ty.i8.topic (sv n8 (-1))) [iword (-1)]
      let ones := String.join (List.replicate 64 "f")
      expect "-1 and -5" (Hex.encode (wordBytes (Values.encode [.i8, .i256]
        (sv n8 (-1), sv n256 (-5), ()))))
        (ones ++ String.join (List.replicate 63 "f") ++ "b")
      expect "the ends" (Hex.encode (wordBytes (Values.encode [.i8, .i128, .i256]
        (sv n8 (-128), sv n128 (greatest 128), sv n256 (least 256), ()))))
        ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80"
          ++ "000000000000000000000000000000007fffffffffffffffffffffffffffffff"
          ++ "8000000000000000000000000000000000000000000000000000000000000000")
      let xs : List Ty.i8.denote := [sv n8 (-1), sv n8 2, sv n8 (-128)]
      expect "a string and an int8 array" (Hex.encode (wordBytes (Values.encode
        [.string, .array .i8] ("hi".toUTF8.toList, xs, ()))))
        ("0000000000000000000000000000000000000000000000000000000000000040"
          ++ "0000000000000000000000000000000000000000000000000000000000000080"
          ++ "0000000000000000000000000000000000000000000000000000000000000002"
          ++ "6869000000000000000000000000000000000000000000000000000000000000"
          ++ "0000000000000000000000000000000000000000000000000000000000000003"
          ++ ones
          ++ "0000000000000000000000000000000000000000000000000000000000000002"
          ++ "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80")
      Artifact.expectParams signed8 [json% { name: "", type: "int8" }] }

def tests : List Test :=
  [width8, width12, width64, width128, width256, converted, boolNoBits, wordShift, literalShift,
    refused, returned, storage, wire]

end Tests.Signed
