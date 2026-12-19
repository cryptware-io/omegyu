import Omegyu.Check
import Tests.Artifact
import Tests.Abi

/-!
# Tuples, structs and fixed arrays

Known answers from outside this code: what `cast` printed for selectors,
event hashes, topics and encodings of structs, tuples in arrays and fixed
arrays of static and dynamic values.  Then a contract that keeps, emits,
reverts with, compares, indexes and passes them on, run as compiled code
against its meaning call by call, with the encodings its strict decoder
refuses, in call data and in what another contract returns.  The round
trip of the encoding is a theorem (`Values.decode_encode`) and is not
tested again.
-/

namespace Tests.Tuple

open Omegyu Omegyu.Dsl Omegyu.Check
open Tests.Abi (request reply utf8)

structure Order where
  owner : Address
  amount : U256
  note : String
  deriving Value

structure Spot where
  who : Address
  size : BitVec 64
  deriving Value

structure Book where
  first : Order
  marks : Vector (BitVec 8) 3
  shut : Bool
  deriving Value

inductive Event where
  | Placed (owner : Indexed Address) (order : Order)
  | Moved (spot : Indexed Spot) (marks : Indexed (Vector (BitVec 8) 2))
  deriving Events

inductive Error where
  | Bad (order : Order)
  deriving Errors

/-- Structs kept whole, as values: none of them derives `Storable`. -/
structure State where
  orders : U256 → Order
  spot : Spot
  grid : Vector (BitVec 16) 3
  deriving Storable

def state : StoreOf State := Store.root _

/-- The tuple and the array of tuples of `cast`'s vector. -/
abbrev Head : Ty := .tuple [.u256, .string, .vector .u8 3]
abbrev Rows : Ty := .array (.tuple [.address, .bool])

abbrev Marks : Ty := .vector .u8 3

/-- A contract that answers structs. -/
structure IMirror where
  /-- An order, as the mirror sees it. -/
  mirror (o : Order) : Call Order
  /-- A spot, as the mirror sees it. -/
  mirrorSpot (s : Spot) : Call Spot
  deriving Interface

/-- Three small numbers as a fixed array. -/
def marks (a b c : Nat) : Marks.denote :=
  ⟨[BitVec.ofNat 8 a, BitVec.ofNat 8 b, BitVec.ofNat 8 c], rfl⟩

def order (owner : Nat) (amount : Nat) (note : String) : (Ty.of Order).denote :=
  (BitVec.ofNat 160 owner, BitVec.ofNat 256 amount, utf8 note, ())

namespace Method

def place : Method .unit :=
  .returning "place" [Order, Marks] .u8 fun (o : Order.Expr _) xs => do
    state.orders[o.amount] ≔ o
    Event.emit (.Placed o.owner o)
    return xs.index 0 + xs.index 1 + xs.index 2

def get : Method .unit := .view "order" [.u256] Order fun k => state.orders[k].load

/-- One field of a struct in storage. -/
def ownerOf : Method .unit := .view "ownerOf" [.u256] .address fun k => do
  let o ← state.orders[k].load
  return o.owner

def setNote : Method .unit := .procedure "setNote" [.u256, .string] fun k note => do
  let o ← state.orders[k].load
  state.orders[k] ≔ o.withNote note

def first : Method .unit := .returning "first" [Head, Rows] Head fun x _ => pure x
def second : Method .unit := .returning "second" [Head, Rows] Rows fun _ y => pure y

def index : Method .unit := .returning "index" [Marks, .u256] .u8 fun xs i => pure (xs.index i)
def put : Method .unit :=
  .returning "put" [Marks, .u256, .u8] Marks fun xs i x => pure (xs.update i x)
/-- Indices known when the contract is compiled. -/
def swap : Method .unit :=
  .returning "swap" [Marks] Marks fun xs => pure (Expr.vector [xs.index 2, xs.index 1, xs.index 0])
def bump : Method .unit :=
  .returning "bump" [Marks] Marks fun xs => pure (xs.update 1 (xs.index 1 + 1))
def toList : Method .unit := .returning "toList" [Marks] (.array .u8) fun xs => pure xs.toArray
def ofList : Method .unit :=
  .returning "ofList" [.array .u8] Marks fun xs => pure (Expr.toVector 3 xs)
def pick : Method .unit :=
  .returning "pick" [.vector .string 2, .u256] .string fun xs i => pure (xs.index i)
def flip : Method .unit :=
  .returning "flip" [.vector .string 2] (.vector .string 2) fun xs =>
    pure (Expr.vector [xs.index 1, xs.index 0])

def same : Method .unit := .returning "same" [Order, Order] .bool fun x y => pure (Expr.eq x y)
def spotAt : Method .unit :=
  .returning "spotAt" [.array Spot, .u256] Spot fun xs i => pure (xs.item i)
def fixed : Method .unit :=
  .returning "fixed" [] Order (pure (Order.Expr.mk 0xa11ce 5 (text "c")))
def refuse : Method .unit := .procedure "refuse" [Order] fun o => Error.revert (.Bad o)
def move : Method .unit :=
  .procedure "move" [Spot, .vector .u8 2] fun s m => Event.emit (.Moved s m)

def keep : Method .unit := .procedure "keep" [Spot] fun s => do state.spot ≔ s
def kept : Method .unit := .view "kept" [] Spot state.spot.load
def size : Method .unit := .view "size" [] .u64 do
  let s ← state.spot.load
  return s.size

def setGrid : Method .unit := .procedure "setGrid" [.vector .u16 3] fun xs => do state.grid ≔ xs
def gridAt : Method .unit := .view "gridAt" [.u256] .u16 fun i => do
  let xs ← state.grid.load
  return xs.index i

/-- A struct within a struct, and a fixed array within it. -/
def owner : Method .unit :=
  .returning "owner" [Book] .address fun (b : Book.Expr _) => pure b.first.owner
def mark : Method .unit :=
  .returning "mark" [Book] .u8 fun (b : Book.Expr _) => pure (b.marks.index 1)
def reopen : Method .unit :=
  .returning "reopen" [Book] Book fun (b : Book.Expr _) => pure (b.withShut (.const false))

def relay : Method .unit :=
  .returning "relay" [.address, Order] Order fun target o => (IMirror.Handle.mk target).mirror o
def relaySpot : Method .unit :=
  .returning "relaySpot" [.address, Spot] Spot fun target s =>
    (IMirror.Handle.mk target).mirrorSpot s

end Method

def orders' : Contract :=
  (Module.ofMethods
      [ Method.place, Method.get, Method.ownerOf, Method.setNote, Method.first, Method.second,
        Method.index, Method.put, Method.swap, Method.bump, Method.toList, Method.ofList,
        Method.pick, Method.flip, Method.same, Method.spotAt, Method.fixed, Method.refuse,
        Method.move, Method.keep, Method.kept, Method.size, Method.setGrid, Method.gridAt,
        Method.owner, Method.mark, Method.reopen, Method.relay, Method.relaySpot ]).deployed
    "Orders" (declared := .of Event Error)

/-- Answers a struct with one more as its amount, and a static one as it is. -/
def honest : Contract :=
  IMirror.Impl.Given.module (ι := .unit)
      { mirror o := pure (o.withAmount (o.amount + 1)), mirrorSpot := pure }
    |>.deployed "Mirror"

/-- Answers the same selectors with words that are no encoding of what the
caller expects: an offset of a string past where it is, and a `uint64` of
65 bits. -/
def liar : Contract :=
  (Module.ofMethods
    [ .returning "mirror" [Order] (.vector .u256 6) fun _ =>
        pure (Expr.vector [0x20, 0xa11ce, 5, 0x80, 1, 0x63]),
      .returning "mirrorSpot" [Spot] (.vector .u256 2) fun _ =>
        pure (Expr.vector [0xa11ce, 18446744073709551616]) ]).deployed "Liar"

/-- Words as digits. -/
def hex (ws : List U256) : String := Hex.encode (wordBytes ws)

/-- What `cast` printed: `cast abi-encode` of `cast`'s vectors, `cast sig`
of the selectors, `cast keccak` of the events and of the encodings an
indexed static struct and fixed array are hashed from, and `cast calldata`
of the error.  A dynamic struct's topic hashes its members in place, a
string without its length, as Solidity's documentation has it. -/
def wire : Test :=
  { name := "tuple: structs, tuples in arrays and fixed arrays encode as cast has them"
    check := do
      let head : Head.denote := (7, utf8 "hello", marks 1 2 3, ())
      let rows : Rows.denote := [(0xa11ce, true, ()), (0xb0b, false, ())]
      expect "a tuple with a fixed array, and an array of tuples"
        (hex (Values.encode [Head, Rows] (head, rows, ())))
        ("0000000000000000000000000000000000000000000000000000000000000040"
          ++ "0000000000000000000000000000000000000000000000000000000000000120"
          ++ "0000000000000000000000000000000000000000000000000000000000000007"
          ++ "00000000000000000000000000000000000000000000000000000000000000a0"
          ++ "0000000000000000000000000000000000000000000000000000000000000001"
          ++ "0000000000000000000000000000000000000000000000000000000000000002"
          ++ "0000000000000000000000000000000000000000000000000000000000000003"
          ++ "0000000000000000000000000000000000000000000000000000000000000005"
          ++ "68656c6c6f000000000000000000000000000000000000000000000000000000"
          ++ "0000000000000000000000000000000000000000000000000000000000000002"
          ++ "00000000000000000000000000000000000000000000000000000000000a11ce"
          ++ "0000000000000000000000000000000000000000000000000000000000000001"
          ++ "0000000000000000000000000000000000000000000000000000000000000b0b"
          ++ "0000000000000000000000000000000000000000000000000000000000000000")
      let names : (Ty.vector .string 2).denote := ⟨[utf8 "a", utf8 "bc"], rfl⟩
      expect "a fixed array of strings"
        (hex (Values.encode [.vector .string 2, .u256] (names, 5, ())))
        ("0000000000000000000000000000000000000000000000000000000000000040"
          ++ "0000000000000000000000000000000000000000000000000000000000000005"
          ++ "0000000000000000000000000000000000000000000000000000000000000040"
          ++ "0000000000000000000000000000000000000000000000000000000000000080"
          ++ "0000000000000000000000000000000000000000000000000000000000000001"
          ++ "6100000000000000000000000000000000000000000000000000000000000000"
          ++ "0000000000000000000000000000000000000000000000000000000000000002"
          ++ "6263000000000000000000000000000000000000000000000000000000000000")
      let tagged : Ty := .tuple [.u8, .string]
      let nested : (Ty.tuple [.vector tagged 2, .bool]).denote :=
        (⟨[(1, utf8 "x", ()), (2, utf8 "yz", ())], rfl⟩, true, ())
      expect "a fixed array of tuples in a tuple"
        (hex (Values.encode [.tuple [.vector tagged 2, .bool]] (nested, ())))
        ("0000000000000000000000000000000000000000000000000000000000000020"
          ++ "0000000000000000000000000000000000000000000000000000000000000040"
          ++ "0000000000000000000000000000000000000000000000000000000000000001"
          ++ "0000000000000000000000000000000000000000000000000000000000000040"
          ++ "00000000000000000000000000000000000000000000000000000000000000c0"
          ++ "0000000000000000000000000000000000000000000000000000000000000001"
          ++ "0000000000000000000000000000000000000000000000000000000000000040"
          ++ "0000000000000000000000000000000000000000000000000000000000000001"
          ++ "7800000000000000000000000000000000000000000000000000000000000000"
          ++ "0000000000000000000000000000000000000000000000000000000000000002"
          ++ "0000000000000000000000000000000000000000000000000000000000000040"
          ++ "0000000000000000000000000000000000000000000000000000000000000002"
          ++ "797a000000000000000000000000000000000000000000000000000000000000")
      let grid : (Ty.vector (.vector .u16 2) 3).denote :=
        ⟨[⟨[1, 2], rfl⟩, ⟨[3, 4], rfl⟩, ⟨[5, 6], rfl⟩], rfl⟩
      expect "a static fixed array of fixed arrays, inline"
        (hex (Values.encode [.vector (.vector .u16 2) 3, .bool] (grid, true, ())))
        (hex ((List.range 6).map fun k => BitVec.ofNat 256 (k + 1)) ++ hex [1])
      expect "the abi names" (Ty.abiName Book)
        "((address,uint256,string),uint8[3],bool)"
      expect "a selector with a struct and a fixed array"
        (Hex.encode (selectorBytes "place" [Order, Marks])) "23acfad4"
      expect "the selector of first" (Hex.encode (selectorBytes "first" [Head, Rows])) "30f8b7b1"
      expect "an event with a struct"
        (hex [signatureHash "Placed" Event.Placed.decl.params])
        "877e3b48128a81842741c36afc5b6617f3a8e032edb09a9bfb85f12af441be56"
      expect "an event with a static struct and a fixed array"
        (hex [signatureHash "Moved" Event.Moved.decl.params])
        "67961208102073608b8ea11b210bd702815563208a74c495e0745e15033c385b"
      expect "the topic of an indexed static struct"
        (hex ((Ty.of Spot).topic (0xa11ce, 9, ())))
        "19df8cfb3db5ac82ec267f6eb23fc664593c6586804e77947e209e03dcbd1ee5"
      expect "the topic of an indexed fixed array"
        (hex ((Ty.vector .u8 2).topic ⟨[3, 4], rfl⟩))
        "2e174c10e159ea99b867ce3205125c24a42d128804e4070ed6fcc8cc98166aa0"
      expect "the topic of an indexed dynamic tuple"
        (hex ((Ty.tuple [.u256, .string]).topic (7, utf8 "hi", ())))
        "7daef431f37c1d4d1f8ac1f0fe1b727fee9de6563dd3fe60ab42e09bb0b1ab55"
      expect "an error with a struct" (Hex.encode (Failure.error Error.Bad.decl
          (Values.encode Error.Bad.decl.params (order 0xa11ce 5 "c", ()))).data)
        ("73c7bba6"
          ++ "0000000000000000000000000000000000000000000000000000000000000020"
          ++ "00000000000000000000000000000000000000000000000000000000000a11ce"
          ++ "0000000000000000000000000000000000000000000000000000000000000005"
          ++ "0000000000000000000000000000000000000000000000000000000000000060"
          ++ "0000000000000000000000000000000000000000000000000000000000000001"
          ++ "6300000000000000000000000000000000000000000000000000000000000000") }

/-- The ABI's JSON names a struct's components, gives a fixed array its
count, and an array of structs is a `tuple[]`. -/
def json : Test :=
  { name := "tuple: the ABI's JSON has a struct's field names and fixed arrays' counts"
    check := do
      let order := json% [
        { name: "owner", type: "address" }, { name: "amount", type: "uint256" },
        { name: "note", type: "string" }
      ]
      let marks := json% { name: "", type: "uint8[3]" }
      Artifact.expectParams orders' [
        json% { name: "", type: "tuple", components: $order },
        marks,
        json% { name: "", type: "tuple[]", components: [
          { name: "who", type: "address" }, { name: "size", type: "uint64" }] },
        json% { name: "", type: "tuple", components: [
          { name: "first", type: "tuple", components: $order },
          { name: "marks", type: "uint8[3]" }, { name: "shut", type: "bool" }] },
        json% { name: "", type: "tuple", components: [
          { name: "", type: "uint256" }, { name: "", type: "string" }, $marks] }
      ] }

/-- How a call that fails with Solidity's panic ends. -/
def panicked (code : Nat) : Ended := .reverted (Failure.panic code).data

/-- How a call refused without data ends. -/
def refused : Ended := .reverted .empty

/-- Calls in turn, each expected to end as given, on both sides. -/
def steps (d : Deployed) : List (String × ByteArray × Ended) → Except String Deployed
  | [] => pure d
  | (what, data, expected) :: rest => do
    let (d, ended) ← Check.call d 0xa11ce data
    expect what ended expected
    steps d rest

def compiled : Test :=
  { name := "tuple: compiled code keeps, emits, compares, indexes and updates them as the meaning"
    check := do
      let d ← Check.deploy orders' 0xa11ce 0x7a11
      let long := "a note of more than thirty-two bytes, to take two words"
      let head : Head.denote := (7, utf8 "hello", marks 1 2 3, ())
      let rows : Rows.denote := [(0xa11ce, true, ()), (0xb0b, false, ())]
      let names : (Ty.vector .string 2).denote := ⟨[utf8 "a", utf8 long], rfl⟩
      let spots : List (Ty.of Spot).denote := [(0xa, 1, ()), (0xb, 2 ^ 64 - 1, ())]
      let book : (Ty.of Book).denote := (order 0xb0b 3 "b", marks 4 5 6, true, ())
      let _ ← steps d
        [ ("an order placed", request "place" [Order, Marks] (order 0xa11ce 5 "c", marks 1 2 3, ()),
            reply .u8 6),
          ("a long note placed",
            request "place" [Order, Marks] (order 0xb0b 9 long, marks 0 0 255, ()), reply .u8 255),
          ("a sum of marks that overflows",
            request "place" [Order, Marks] (order 0xb0b 9 long, marks 1 0 255, ()), panicked 0x11),
          ("an order read back", request "order" [.u256] (5, ()),
            reply Order (order 0xa11ce 5 "c")),
          ("the long one", request "order" [.u256] (9, ()), reply Order (order 0xb0b 9 long)),
          ("none", request "order" [.u256] (1, ()), reply Order (order 0 0 "")),
          ("an owner alone", request "ownerOf" [.u256] (9, ()), reply .address 0xb0b),
          ("a note replaced", request "setNote" [.u256, .string] (5, utf8 long, ()),
            reply .unit ()),
          ("the rest kept", request "order" [.u256] (5, ()), reply Order (order 0xa11ce 5 long)),
          ("cast's tuple", request "first" [Head, Rows] (head, rows, ()), reply Head head),
          ("cast's array of tuples", request "second" [Head, Rows] (head, rows, ()),
            reply Rows rows),
          ("a mark", request "index" [Marks, .u256] (marks 4 5 6, 2, ()), reply .u8 6),
          ("a mark at the count", request "index" [Marks, .u256] (marks 4 5 6, 3, ()),
            panicked 0x32),
          ("a mark far out", request "index" [Marks, .u256] (marks 4 5 6, 2 ^ 255, ()),
            panicked 0x32),
          ("a mark replaced", request "put" [Marks, .u256, .u8] (marks 4 5 6, 0, 9, ()),
            reply Marks (marks 9 5 6)),
          ("a mark replaced at the count",
            request "put" [Marks, .u256, .u8] (marks 4 5 6, 3, 9, ()), panicked 0x32),
          ("marks swapped", request "swap" [Marks] (marks 4 5 6, ()), reply Marks (marks 6 5 4)),
          ("a mark bumped", request "bump" [Marks] (marks 4 5 6, ()), reply Marks (marks 4 6 6)),
          ("a mark bumped over", request "bump" [Marks] (marks 4 255 6, ()), panicked 0x11),
          ("marks as an array", request "toList" [Marks] (marks 4 5 6, ()),
            reply (.array .u8) [4, 5, 6]),
          ("an array of three as marks", request "ofList" [.array .u8] ([7, 8, 9], ()),
            reply Marks (marks 7 8 9)),
          ("an array of two as marks", request "ofList" [.array .u8] ([7, 8], ()), panicked 0x32),
          ("a string of two", request "pick" [.vector .string 2, .u256] (names, 1, ()),
            reply .string (utf8 long)),
          ("a string at the count", request "pick" [.vector .string 2, .u256] (names, 2, ()),
            panicked 0x32),
          ("strings flipped", request "flip" [.vector .string 2] (names, ()),
            reply (.vector .string 2) ⟨[utf8 long, utf8 "a"], rfl⟩),
          ("the same orders",
            request "same" [Order, Order] (order 1 2 long, order 1 2 long, ()), reply .bool true),
          ("orders with other notes",
            request "same" [Order, Order] (order 1 2 long, order 1 2 "", ()), reply .bool false),
          ("orders with other owners",
            request "same" [Order, Order] (order 1 2 "", order 3 2 "", ()), reply .bool false),
          ("a static struct out of an array", request "spotAt" [.array Spot, .u256] (spots, 1, ()),
            reply Spot (0xb, 2 ^ 64 - 1, ())),
          ("a struct known now", request "fixed" [] (), reply Order (order 0xa11ce 5 "c")),
          ("an error with a struct", request "refuse" [Order] (order 0xa11ce 5 "c", ()),
            .reverted
              (Failure.error Error.Bad.decl
                (Values.encode Error.Bad.decl.params (order 0xa11ce 5 "c", ()))).data),
          ("an event with an indexed struct and fixed array",
            request "move" [Spot, .vector .u8 2] ((0xa11ce, 9, ()), ⟨[3, 4], rfl⟩, ()),
            reply .unit ()),
          ("a static struct kept", request "keep" [Spot] ((0xa, 7, ()), ()), reply .unit ()),
          ("read back", request "kept" [] (), reply Spot (0xa, 7, ())),
          ("a field of it", request "size" [] (), reply .u64 7),
          ("a fixed array kept",
            request "setGrid" [.vector .u16 3] (⟨[1, 2, 3], rfl⟩, ()), reply .unit ()),
          ("a value of it", request "gridAt" [.u256] (2, ()), reply .u16 3),
          ("past it", request "gridAt" [.u256] (3, ()), panicked 0x32),
          ("a field of a field", request "owner" [Book] (book, ()), reply .address 0xb0b),
          ("a fixed array in a struct", request "mark" [Book] (book, ()), reply .u8 5),
          ("a struct with a field replaced", request "reopen" [Book] (book, ()),
            reply Book (order 0xb0b 3 "b", marks 4 5 6, false, ())) ] }

/-- The words of a request with one word replaced. -/
def tampered (data : ByteArray) (word : Nat) (w : U256) : ByteArray :=
  let ws := Tests.Abi.words (Hex.encode (data.extract 4 data.size))
  data.extract 0 4 ++ wordBytes (ws.set word w)

def refusedData : Test :=
  { name := "tuple: the encodings the decoder refuses, in call data, on both sides"
    check := do
      let d ← Check.deploy orders' 0xa11ce 0x7a12
      let rows : Rows.denote := [(0xa11ce, true, ()), (0xb0b, false, ())]
      let head : Head.denote := (7, utf8 "hello", marks 1 2 3, ())
      let pair := request "first" [Head, Rows] (head, rows, ())
      let placed := request "place" [Order, Marks] (order 0xa11ce 5 "c", marks 1 2 3, ())
      let _ ← steps d
        [ ("a flag of 2 in a tuple of an array", tampered pair 13 2, refused),
          ("a uint8 of 256 in a fixed array", tampered pair 4 256, refused),
          ("a uint8 of 256 in a fixed array beside a struct", tampered placed 1 256, refused),
          ("a struct whose string is past where its tail starts", tampered placed 6 0x80,
            refused),
          ("a struct whose offset is past where the tails start", tampered placed 0 0x100,
            refused),
          ("a struct cut short", placed.extract 0 (placed.size - 32), refused),
          ("a fixed array of strings with an offset past its string",
            tampered (request "pick" [.vector .string 2, .u256]
              (⟨[utf8 "a", utf8 "bc"], rfl⟩, 0, ())) 3 0xc0, refused) ] }

def calls : Test :=
  { name := "tuple: a struct passed to another contract and returned, and lies refused"
    check := do
      let mut net ← Net.new.deploy orders' 0xa11ce 0x7a13 ()
      net ← net.deploy honest 0xa11ce 0x3e ()
      net ← net.deploy liar 0xa11ce 0x11e ()
      let relay := Method.relay.sig
      let relaySpot := Method.relaySpot.sig
      let long := "a note of more than thirty-two bytes, to take two words"
      let (_, r) ← net.call 0xa11ce 0x7a13 relay (0x3e, order 0xb0b 9 long, ())
      expect "the order back with one more" r (.returned (wordBytes (Values.encode [Order]
        (order 0xb0b 10 long, ()))))
      let (_, r) ← net.call 0xa11ce 0x7a13 relaySpot (0x3e, (0xb0b, 2 ^ 64 - 1, ()), ())
      expect "a static struct back" r
        (.returned (wordBytes (Values.encode [Spot] ((0xb0b, 2 ^ 64 - 1, ()), ()))))
      let (_, r) ← net.call 0xa11ce 0x7a13 relay (0x11e, order 0xb0b 9 long, ())
      expect "a struct whose string is past where its tail starts, returned" r refused
      let (_, r) ← net.call 0xa11ce 0x7a13 relaySpot (0x11e, (0xb0b, 1, ()), ())
      expect "a uint64 of 65 bits returned" r refused }

def tests : List Test := [wire, json, compiled, refusedData, calls]

end Tests.Tuple
