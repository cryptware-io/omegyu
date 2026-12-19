import Omegyu
import Omegyu.Check
import Tests.Unit

/-!
# Values on the wire

The ABI's encoding in the meaning against vectors that `cast abi-encode`
and `cast calldata` of Foundry 1.8.6 printed: values encode to the same
bytes, and a contract of byte strings called through `Contract.call` with
`cast`'s call data answers with `cast`'s bytes.  These are known answers
from outside this code.  That an encoding is read back, and that only an
encoding is read, are theorems of `Omegyu/Logic/Abi.lean` and are not
tested here.

The last tests compare compiled code with the source meaning on `cast`'s
call data, on encodings the strict reading refuses, and on byte strings
kept in storage, used as keys and compared,
at the lengths where their layout in storage changes.
-/

namespace Tests.Abi

open Omegyu Omegyu.Dsl

def hex (text : String) : ByteArray := (Hex.decode text).getD .empty

def words (text : String) : List U256 :=
  let bytes := hex text
  bytesWords bytes 0 (bytes.size / 32)

def utf8 (s : String) : List UInt8 := s.toUTF8.toList

/-- Fails unless the values encode to the vector. -/
def roundTrip (what : String) (τs : List Ty) (vs : Values τs) (vector : String) :
    Except String Unit :=
  expect s!"{what}: the encoding" (Hex.encode (wordBytes (Values.encode τs vs))) vector

def nested : List Ty := [.u256, .string, .tuple [.u8, .bytes], .bytes]

def nestedVector : String :=
  "0000000000000000000000000000000000000000000000000000000000000007"
  ++ "0000000000000000000000000000000000000000000000000000000000000080"
  ++ "00000000000000000000000000000000000000000000000000000000000000c0"
  ++ "0000000000000000000000000000000000000000000000000000000000000140"
  ++ "0000000000000000000000000000000000000000000000000000000000000005"
  ++ "68656c6c6f000000000000000000000000000000000000000000000000000000"
  ++ "0000000000000000000000000000000000000000000000000000000000000003"
  ++ "0000000000000000000000000000000000000000000000000000000000000040"
  ++ "0000000000000000000000000000000000000000000000000000000000000003"
  ++ "0102030000000000000000000000000000000000000000000000000000000000"
  ++ "0000000000000000000000000000000000000000000000000000000000000028"
  ++ "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
  ++ "2021222324252627000000000000000000000000000000000000000000000000"

def vectors : Test :=
  { name := "abi: values encode to cast's bytes"
    check := do
      roundTrip "a nested tuple" nested
        ((7 : U256), utf8 "hello", ((3 : BitVec 8), [1, 2, 3], ()),
          (List.range 40).map UInt8.ofNat, ())
        nestedVector
      roundTrip "empty byte strings" [.string, .bytes] ([], [], ())
        ("0000000000000000000000000000000000000000000000000000000000000040"
          ++ "0000000000000000000000000000000000000000000000000000000000000060"
          ++ "0000000000000000000000000000000000000000000000000000000000000000"
          ++ "0000000000000000000000000000000000000000000000000000000000000000")
      roundTrip "a string of one word" [.string] (utf8 "abcdefghijklmnopqrstuvwxyz012345", ())
        ("0000000000000000000000000000000000000000000000000000000000000020"
          ++ "0000000000000000000000000000000000000000000000000000000000000020"
          ++ "6162636465666768696a6b6c6d6e6f707172737475767778797a303132333435")
      roundTrip "static values" [.address, .bool, .bytes4]
        ((0xa11ce : Address), true, (0xdeadbeef : BitVec 32), ())
        ("00000000000000000000000000000000000000000000000000000000000a11ce"
          ++ "0000000000000000000000000000000000000000000000000000000000000001"
          ++ "deadbeef00000000000000000000000000000000000000000000000000000000")
      roundTrip "a dynamic tuple first" [.tuple [.string, .u256], .string]
        ((utf8 "hi", (9 : U256), ()), utf8 "yo", ())
        ("0000000000000000000000000000000000000000000000000000000000000040"
          ++ "00000000000000000000000000000000000000000000000000000000000000c0"
          ++ "0000000000000000000000000000000000000000000000000000000000000040"
          ++ "0000000000000000000000000000000000000000000000000000000000000009"
          ++ "0000000000000000000000000000000000000000000000000000000000000002"
          ++ "6869000000000000000000000000000000000000000000000000000000000000"
          ++ "0000000000000000000000000000000000000000000000000000000000000002"
          ++ "796f000000000000000000000000000000000000000000000000000000000000") }

/-- That the words are refused is a theorem.  That refusing them takes no
longer than the words are is not: a reader that built the bytes a length
word announces would not end on this one. -/
def hugeLength : Test :=
  { name := "abi: a length of more bytes than there are is refused without reading them"
    check :=
      let ws := (words nestedVector).set 4 (BitVec.ofNat 256 (2 ^ 255))
      if (Values.decode nested ws).isSome then throw "the words were read as values" else pure () }

/-! ## A contract of byte strings -/

inductive Event where
  /-- A string said, as a topic and as data, with its length. -/
  | Said (topic : Indexed String) (text : String) (length : U256)
  deriving Events

inductive Error where
  | TooLong (text : String) (length : U256)
  deriving Errors

namespace Method

def name : Method .unit := .returning "name" [] .string (pure (text "Omegyu"))

def echo : Method .unit := .returning "echo" [.string] .string fun s => pure s

def hash : Method .unit := .returning "hash" [.bytes] .bytes32 fun data => pure data.keccak

def join : Method .unit := .returning "join" [.bytes, .bytes] .bytes fun a b => pure (a ++ b)

def say : Method .unit := .procedure "say" [.string] fun s => do
  let length ← val s.toBytes.length
  require length ≤ 8 else Error.revert (.TooLong s length)
  Event.emit (.Said s s length)

end Method

def notes : Contract :=
  (Module.ofMethods [Method.name, Method.echo, Method.hash, Method.join, Method.say]).deployed
    "Notes" (declared := .of Event Error)

def context : Context := Check.context {} 0x7070 0xa11ce 0

/-- What a call with `cast`'s call data returns, as digits. -/
def answer (data : String) : Except String String :=
  match notes.call context (hex data) {} with
  | .ok (out, _) => pure (Hex.encode out)
  | .error failure => throw s!"reverted {Hex.encode failure.data}"

def calls : Test :=
  { name := "abi: a contract of byte strings answers cast's call data with cast's bytes"
    check := do
      expect "name()" (← answer "06fdde03")
        ("0000000000000000000000000000000000000000000000000000000000000020"
          ++ "0000000000000000000000000000000000000000000000000000000000000006"
          ++ "4f6d656779750000000000000000000000000000000000000000000000000000")
      let hello :=
        "0000000000000000000000000000000000000000000000000000000000000020"
          ++ "000000000000000000000000000000000000000000000000000000000000000b"
          ++ "68656c6c6f20776f726c64000000000000000000000000000000000000000000"
      expect "echo(string)" (← answer ("f15da729" ++ hello)) hello
      expect "hash(bytes)"
        (← answer ("aa1e84de"
          ++ "0000000000000000000000000000000000000000000000000000000000000020"
          ++ "0000000000000000000000000000000000000000000000000000000000000005"
          ++ "68656c6c6f000000000000000000000000000000000000000000000000000000"))
        "1c8aff950685c2ed4bc3174f3472287b56d9517b9c948127319a09a7a36deac8"
      expect "join(bytes,bytes)"
        (← answer ("1bc2d0a1"
          ++ "0000000000000000000000000000000000000000000000000000000000000040"
          ++ "0000000000000000000000000000000000000000000000000000000000000080"
          ++ "0000000000000000000000000000000000000000000000000000000000000002"
          ++ "0102000000000000000000000000000000000000000000000000000000000000"
          ++ "0000000000000000000000000000000000000000000000000000000000000003"
          ++ "0304050000000000000000000000000000000000000000000000000000000000"))
        ("0000000000000000000000000000000000000000000000000000000000000020"
          ++ "0000000000000000000000000000000000000000000000000000000000000005"
          ++ "0102030405000000000000000000000000000000000000000000000000000000") }

def say (text : String) : ByteArray :=
  hex ("d5c61301"
    ++ "0000000000000000000000000000000000000000000000000000000000000020"
    ++ Hex.encode (wordBytes (Ty.string.encode (utf8 text))))

def signals : Test :=
  { name := "abi: an event's topics and data and an error's data are the ABI's"
    check := do
      match notes.call context (say "hey") {} with
      | .error failure => throw s!"say(hey) reverted {Hex.encode failure.data}"
      | .ok (_, state) =>
        let some event := state.logs.head? | throw "say(hey) logged nothing"
        expect "the topics" (event.topics.map fun w => Hex.encode (wordBytes [w]))
          ["06c032a4d67eb9ae38bdca6ab7bf05fded9be8ae04a3d71237ddb7d9e4b14460",
            "77dcd57beb1f0f2e28ea0f01df187f9912d3a78de5e0bd8abf37307a7e9b7596"]
        expect "the data" (Hex.encode event.data)
          ("0000000000000000000000000000000000000000000000000000000000000040"
            ++ "0000000000000000000000000000000000000000000000000000000000000003"
            ++ "0000000000000000000000000000000000000000000000000000000000000003"
            ++ "6865790000000000000000000000000000000000000000000000000000000000")
      match notes.call context (say "far too long") {} with
      | .ok _ => throw "say(far too long) returned"
      | .error failure =>
        expect "the error's data" (Hex.encode failure.data)
          ("aa070640"
            ++ "0000000000000000000000000000000000000000000000000000000000000040"
            ++ "000000000000000000000000000000000000000000000000000000000000000c"
            ++ "000000000000000000000000000000000000000000000000000000000000000c"
            ++ "66617220746f6f206c6f6e670000000000000000000000000000000000000000") }

/-- A word of call data, as digits. -/
def digits (n : Nat) : String := Hex.encode (wordBytes [BitVec.ofNat 256 n])

/-- The call data of `echo` with the words given after the selector. -/
def echo (ws : List String) : ByteArray := hex ("f15da729" ++ String.join ws)

/-- "hello world" and zeros up to a word. -/
def helloWorld : String := "68656c6c6f20776f726c64000000000000000000000000000000000000000000"

def compiled : Test :=
  { name := "abi: compiled code reads and writes byte strings as the meaning does"
    check := do
      let d ← Check.deploy notes 0xa11ce 0x7070
      let returns (what : String) (d : Check.Deployed) (data : ByteArray) :
          Except String Check.Deployed := do
        match ← Check.call d 0xa11ce data with
        | (d, .returned _) => pure d
        | (_, .reverted out) => throw s!"{what} reverted {Hex.encode out}"
      let reverts (what : String) (d : Check.Deployed) (data : ByteArray) :
          Except String Unit := do
        match ← Check.call d 0xa11ce data with
        | (_, .returned out) => throw s!"{what} returned {Hex.encode out}"
        | (_, .reverted _) => pure ()
      let d ← returns "name()" d (hex "06fdde03")
      let d ← returns "echo" d (echo [digits 0x20, digits 11, helloWorld])
      let d ← returns "echo of the empty string" d (echo [digits 0x20, digits 0])
      let d ← returns "echo of 32 bytes" d (echo [digits 0x20, digits 32, digits (2 ^ 256 - 1)])
      let d ← returns "echo with bytes after the encoding" d
        (echo [digits 0x20, digits 11, helloWorld, digits 7])
      let d ← returns "hash(bytes)" d
        (hex ("aa1e84de" ++ digits 0x20 ++ digits 5
          ++ "68656c6c6f000000000000000000000000000000000000000000000000000000"))
      let d ← returns "join(bytes,bytes)" d
        (hex ("1bc2d0a1" ++ digits 0x40 ++ digits 0x80 ++ digits 2
          ++ "0102000000000000000000000000000000000000000000000000000000000000" ++ digits 3
          ++ "0304050000000000000000000000000000000000000000000000000000000000"))
      let d ← returns "say(hey)" d (say "hey")
      reverts "say(far too long)" d (say "far too long")
      -- Encodings the strict reading refuses, each for one reason.
      reverts "an offset past the head" d (echo [digits 0x40, digits 0, digits 0])
      reverts "a byte after the string that is not zero" d
        (echo [digits 0x20, digits 11,
          "68656c6c6f20776f726c64000000000000000000000000000000000000000001"])
      reverts "a string cut short" d (echo [digits 0x20, digits 33, helloWorld])
      reverts "a length of more bytes than there are" d
        (echo [digits 0x20, digits (2 ^ 255), helloWorld])
      reverts "no length word" d (echo [digits 0x20])
      reverts "no arguments" d (echo [])
      reverts "tails exchanged" d
        (hex ("1bc2d0a1" ++ digits 0x80 ++ digits 0x40 ++ digits 2
          ++ "0102000000000000000000000000000000000000000000000000000000000000" ++ digits 3
          ++ "0304050000000000000000000000000000000000000000000000000000000000")) }

/-! ## Byte strings kept, used as keys and compared -/

/-- A string, and numbers under strings. -/
structure State where
  motto : String
  scores : String → U256
  deriving Storable

def state : StoreOf State := Store.root _

namespace Method

def setMotto : Method .unit := .procedure "setMotto" [.string] fun s => do
  state.motto ≔ s

def getMotto : Method .unit := .returning "motto" [] .string state.motto.load

def setScore : Method .unit := .procedure "setScore" [.string, .u256] fun who score => do
  state.scores[who] ≔ score

def score : Method .unit := .returning "score" [.string] .u256 fun who => state.scores[who].load

def same : Method .unit := .returning "same" [.string, .string] .bool fun a b => pure (Expr.eq a b)

end Method

def kept : Contract :=
  (Module.ofMethods [Method.setMotto, Method.getMotto, Method.setScore, Method.score,
      Method.same]).deployed "Kept"

/-- The call data of a method at values. -/
def request (name : String) (τs : List Ty) (vs : Values τs) : ByteArray :=
  selectorBytes name τs ++ wordBytes (Values.encode τs vs)

/-- The bytes of a returned value. -/
def reply (τ : Ty) (v : τ.denote) : Check.Ended :=
  .returned (wordBytes (Values.encode [τ] (v, ())))

/-- A string of a length, its bytes counting up from a start. -/
def counted (length start : Nat) : List UInt8 :=
  (List.range length).map fun i => UInt8.ofNat (start + i)

def storage : Test :=
  { name := "abi: byte strings kept in storage, as keys and compared, compiled against meaning"
    check := do
      let mut d ← Check.deploy kept 0xa11ce 0x7071
      -- Below, at and above the 32 bytes where the layout changes, and a
      -- short string over a long one.
      for length in [3, 0, 31, 32, 33, 64, 70, 5] do
        let text := counted length 65
        let (d', _) ← Check.call d 0xa11ce (request "setMotto" [.string] (text, ()))
        let (d', r) ← Check.call d' 0xa11ce (request "motto" [] ())
        d := d'
        expect s!"the motto of {length} bytes" r (reply .string text)
      for (who, score) in [(counted 5 97, 7), (counted 40 97, 9), ([], 11)] do
        let (d', _) ← Check.call d 0xa11ce
          (request "setScore" [.string, .u256] (who, BitVec.ofNat 256 score, ()))
        d := d'
      let (d', r) ← Check.call d 0xa11ce (request "score" [.string] (counted 40 97, ()))
      expect "the score under a long key" r (reply .u256 9)
      let (d', r) ← Check.call d' 0xa11ce (request "score" [.string] (counted 5 97, ()))
      expect "the score under a short key" r (reply .u256 7)
      let (d', r) ← Check.call d' 0xa11ce (request "score" [.string] ([], ()))
      expect "the score under the empty key" r (reply .u256 11)
      let (d', r) ← Check.call d' 0xa11ce (request "score" [.string] (counted 6 97, ()))
      expect "the score under a key never written" r (reply .u256 0)
      d := d'
      for (a, b, equal) in
          [(counted 5 97, counted 5 97, true), (counted 5 97, counted 5 98, false),
            (counted 5 97, counted 6 97, false), ([], [], true),
            (counted 70 1, counted 70 1, true),
            (counted 70 1, counted 69 1 ++ [0], false)] do
        let (d', r) ← Check.call d 0xa11ce (request "same" [.string, .string] (a, b, ()))
        d := d'
        expect s!"whether strings of {a.length} and {b.length} bytes are the same" r
          (reply .bool equal) }

/-- The same contract, deployed with its motto and a score to start with. -/
def founded : Contract :=
  let ctor : Action [String, U256, String] Unit := fun text score who => do
    state.motto ≔ text
    state.scores[who] ≔ score
  (Module.ofMethods [Method.getMotto, Method.score]).deployed "Founded" ctor

def constructed : Test :=
  { name := "abi: a constructor reads byte strings after the creation code, compiled"
    check := do
      for (length, who) in [(5, 3), (0, 0), (32, 32), (70, 41)] do
        let text := counted length 65
        let name := counted who 97
        let args := wordBytes (Values.encode [.string, .u256, .string]
          (text, BitVec.ofNat 256 (length + 1), name, ()))
        let d ← Check.deploy founded 0xa11ce 0x7072 args
        let (d, r) ← Check.call d 0xa11ce (request "motto" [] ())
        expect s!"the motto of {length} bytes given at deployment" r (reply .string text)
        let (_, r) ← Check.call d 0xa11ce (request "score" [.string] (name, ()))
        expect s!"the score given at deployment under a name of {who} bytes" r
          (reply .u256 (BitVec.ofNat 256 (length + 1)))
      -- Arguments cut short are refused on both sides.
      let whole := wordBytes (Values.encode [.string, .u256, .string]
        (counted 5 65, 1, counted 3 97, ()))
      match Check.deploy founded 0xa11ce 0x7072 (whole.extract 0 (whole.size - 1)) with
      | .ok _ => throw "arguments cut short were accepted"
      | .error message =>
        unless message.startsWith "deployment reverted on both sides" do throw message }

/-- A contract whose constructor takes a value of no words. -/
def unitArgument : Contract :=
  (Module.ofMethods [Method.score]).deployed "UnitArgument"
    (show Action [Unit] Unit from fun _ => pure ())

def wordless : Test :=
  { name := "abi: a constructor's argument of no words is read from no data, compiled"
    check := do
      let d ← Check.deploy unitArgument 0xa11ce 0x7072 .empty
      let (_, r) ← Check.call d 0xa11ce (request "score" [.string] ([], ()))
      expect "no score before any is set" r (reply .u256 0) }

/-! ## Events containing more elements than input words -/

namespace ZeroWidth

def units : EventDecl := { name := "Units", params := [.array .unit], indexed := [false] }

def send : Method .unit :=
  .procedure "send" [] (emitEvent units (.const [(), (), ()], ()))

def contract : Contract := (Module.ofMethods [send]).deployed "ZeroWidth"

/-- The array contains three elements and occupies two ABI words. An
input decoder that bounds the count by those two words would lose it. -/
def logged : Test :=
  { name := "abi: a log preserves the count of zero-width elements"
    check := do
      let d ← Check.deploy contract 0xa11ce 0x7070
      let (after, result) ← Check.call d 0xa11ce (Check.calldata "send" [] [])
      expect "send" result (.returned .empty)
      let [event] := after.state.logs | throw "expected one log"
      expect "offset and count" (Hex.encode event.data) (digits 32 ++ digits 3) }

end ZeroWidth

/-! ## Arrays -/

/-- Digits followed by zeros up to a word. -/
def padded (digits : String) : String :=
  digits ++ String.ofList (List.replicate (64 - digits.length % 64) '0')

/-- Fails unless the values encode to the vector and the vector is read
back: as values with the same encoding, which are the same values
(`Values.encode_injective`). -/
def bothWays (what : String) (τs : List Ty) (vs : Values τs) (vector : String) :
    Except String Unit := do
  roundTrip what τs vs vector
  unless (Values.decode τs (words vector)).map (Values.encode τs) == some (words vector) do
    throw s!"{what}: the vector is not read back as the values"

/-- What `cast abi-encode 'f(uint256[],string[],uint8)' '[1,2,3]'
'["hi","a string of more than thirty-two bytes, here"]' 7` prints. -/
def mixedVector : String :=
  String.join ([0x60, 0xe0, 7, 3, 1, 2, 3, 2, 0x40, 0x80, 2].map digits)
    ++ padded "6869" ++ digits 0x2c
    ++ "6120737472696e67206f66206d6f7265207468616e207468697274792d74776f"
    ++ padded "2062797465732c2068657265"

/-- What `cast abi-encode 'f(uint256[][])' '[[1,2],[],[3]]'` prints. -/
def nestedArrayVector : String :=
  String.join ([0x20, 3, 0x60, 0xc0, 0xe0, 2, 1, 2, 0, 1, 3].map digits)

def arrays : Test :=
  { name := "abi: arrays encode to cast's bytes and are read back from them"
    check := do
      bothWays "arrays of words and of strings" [.array .u256, .array .string, .u8]
        ([1, 2, 3], [utf8 "hi", utf8 "a string of more than thirty-two bytes, here"],
          (7 : BitVec 8), ())
        mixedVector
      bothWays "an array of arrays" [.array (.array .u256)] ([[1, 2], [], [3]], ())
        nestedArrayVector
      bothWays "an empty array" [.array .address] ([], ()) (digits 0x20 ++ digits 0)
      -- A length of more values than there are words reads nothing.
      let huge := (words nestedArrayVector).set 1 (BitVec.ofNat 256 (2 ^ 255))
      if (Values.decode [.array (.array .u256)] huge).isSome then
        throw "an array longer than its words was read"
      -- Offsets that do not follow each other are refused.
      let swapped := ((words nestedArrayVector).set 2 0xc0).set 3 0x60
      if (Values.decode [.array (.array .u256)] swapped).isSome then
        throw "an array whose values are out of order was read" }

/-! ### Arrays in compiled code -/

/-- A tuple of a small integer and a string. -/
abbrev tagged : Ty := .tuple [.u8, .string]

namespace Method

def total : Method .unit := .returning "total" [.array .u256] .u256 fun xs =>
  forRange xs.count 0 fun i sum => pure (sum + xs.item i)

def pick : Method .unit := .returning "pick" [.array .address, .u256] .address fun xs i =>
  pure (xs.item i)

def flags : Method .unit := .returning "flags" [.array .bool] .u256 fun xs => pure xs.count

def echoAll : Method .unit :=
  .returning "echoAll" [.array .string] (.array .string) fun xs => pure xs

def nest : Method .unit :=
  .returning "nest" [.array (.array .u256)] (.array (.array .u256)) fun xs => pure xs

def pairs : Method .unit :=
  .returning "pairs" [.array tagged, .u256] tagged fun xs i => pure (xs.item i)

def append : Method .unit :=
  .returning "append" [.array .u256, .u256] (.array .u256) fun xs x => pure (xs.push x)

def appendName : Method .unit :=
  .returning "appendName" [.array .string, .string] (.array .string) fun xs x =>
    pure (xs.push x)

def sameAll : Method .unit :=
  .returning "sameAll" [.array tagged, .array tagged] .bool fun xs ys => pure (Expr.eq xs ys)

def primes : Method .unit :=
  .returning "primes" [] (.array .u256) (pure (.const [2, 3, 5, 7]))

def names : Method .unit :=
  .returning "names" [] (.array .string)
    (pure (.const [utf8 "a", utf8 "a name of more than thirty-two bytes, to span"]))

end Method

def lists : Contract :=
  (Module.ofMethods
    [Method.total, Method.pick, Method.flags, Method.echoAll, Method.nest, Method.pairs,
      Method.append, Method.appendName, Method.sameAll, Method.primes, Method.names]).deployed
    "Lists"

def compiledArrays : Test :=
  { name := "abi: compiled code reads, indexes, grows and writes arrays as the meaning does"
    check := do
      let d ← Check.deploy lists 0xa11ce 0x7073
      let ask (what : String) (data : ByteArray) (expected : Check.Ended) :
          Except String Unit := do
        let (_, r) ← Check.call d 0xa11ce data
        expect what r expected
      let refused (what : String) (data : ByteArray) : Except String Unit := do
        match ← Check.call d 0xa11ce data with
        | (_, .returned out) => throw s!"{what} returned {Hex.encode out}"
        | (_, .reverted _) => pure ()
      let long := utf8 "a string of more than thirty-two bytes, here"
      ask "the sum of three" (request "total" [.array .u256] ([1, 2, 3], ())) (reply .u256 6)
      ask "the sum of none" (request "total" [.array .u256] ([], ())) (reply .u256 0)
      ask "the second address"
        (request "pick" [.array .address, .u256] ([0xa, 0xb, 0xc], 1, ())) (reply .address 0xb)
      refused "an index at the count"
        (request "pick" [.array .address, .u256] ([0xa, 0xb, 0xc], 3, ()))
      ask "the count of flags" (request "flags" [.array .bool] ([true, false, true], ()))
        (reply .u256 3)
      for xs in [[], [utf8 "hi"], [utf8 "hi", long, [], utf8 "yo"]] do
        ask s!"{xs.length} strings echoed" (request "echoAll" [.array .string] (xs, ()))
          (reply (.array .string) xs)
      ask "arrays of arrays echoed"
        (request "nest" [.array (.array .u256)] ([[1, 2], [], [3]], ()))
        (reply (.array (.array .u256)) [[1, 2], [], [3]])
      ask "a pair with a string out of an array"
        (request "pairs" [.array tagged, .u256]
          ([(1, utf8 "one", ()), (2, long, ()), (3, [], ())], 1, ()))
        (reply tagged (2, long, ()))
      ask "a word appended"
        (request "append" [.array .u256, .u256] ([4, 5], 6, ())) (reply (.array .u256) [4, 5, 6])
      ask "a word appended to none"
        (request "append" [.array .u256, .u256] ([], 6, ())) (reply (.array .u256) [6])
      ask "a string appended"
        (request "appendName" [.array .string, .string] ([utf8 "a", long], utf8 "z", ()))
        (reply (.array .string) [utf8 "a", long, utf8 "z"])
      let some : List tagged.denote := [(1, utf8 "one", ()), (2, long, ())]
      for (other, equal) in
          [(some, true), ([(1, utf8 "one", ()), (2, utf8 "two", ())], false),
            ([(1, utf8 "one", ()), (3, long, ())], false), ([(1, utf8 "one", ())], false),
            ([], false)] do
        ask s!"whether arrays of 2 and {other.length} pairs are the same"
          (request "sameAll" [.array tagged, .array tagged] (some, other, ()))
          (reply .bool equal)
      ask "whether two empty arrays are the same"
        (request "sameAll" [.array tagged, .array tagged] ([], [], ()))
        (reply .bool true)
      ask "an array constant" (request "primes" [] ()) (reply (.array .u256) [2, 3, 5, 7])
      ask "an array of strings constant" (request "names" [] ())
        (reply (.array .string)
          [utf8 "a", utf8 "a name of more than thirty-two bytes, to span"])
      -- Encodings the strict reading refuses.
      let selector (name : String) (τs : List Ty) : String := Hex.encode (selectorBytes name τs)
      refused "a flag that is neither 0 nor 1"
        (hex (selector "flags" [.array .bool] ++ digits 0x20 ++ digits 2 ++ digits 1 ++ digits 2))
      refused "an address with high bits"
        (hex (selector "pick" [.array .address, .u256] ++ digits 0x40 ++ digits 0 ++ digits 1
          ++ digits (2 ^ 160)))
      refused "a count of more words than there are"
        (hex (selector "total" [.array .u256] ++ digits 0x20 ++ digits 3 ++ digits 1 ++ digits 2))
      refused "a count that wraps"
        (hex (selector "total" [.array .u256] ++ digits 0x20 ++ digits (2 ^ 255) ++ digits 1))
      refused "strings out of order"
        (hex (selector "echoAll" [.array .string] ++ digits 0x20 ++ digits 2 ++ digits 0x80
          ++ digits 0x40 ++ digits 2 ++ padded "6869" ++ digits 2 ++ padded "796f"))
      refused "an array's offset past the head"
        (hex (selector "total" [.array .u256] ++ digits 0x40 ++ digits 0 ++ digits 0)) }

def tests : List Test :=
  [vectors, hugeLength, calls, signals, compiled, storage, constructed, wordless,
    ZeroWidth.logged, arrays, compiledArrays]

end Tests.Abi
