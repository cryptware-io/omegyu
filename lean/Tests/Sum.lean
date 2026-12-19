import Omegyu.Check
import Tests.Artifact
import Tests.Abi

/-!
# Sums of values

Known answers from outside this code: what `cast` printed for the
encodings of an enum and of sums with static and dynamic alternatives, the
selector and the event hashes, the topic of an indexed static sum and the
data of an error.  Then a contract that takes, returns, keeps, keys,
compares, emits and reverts with sums, inside structs and arrays, and
passes them to another contract, run as compiled code against its meaning
call by call, with the encodings its strict decoder refuses: a tag past
the last alternative, and an alternative not held that is not zero.  That
an encoding is read back and that only an encoding is read are theorems
(`Values.decode_encode`, `Values.decode_sound`), and so is the case
analysis (`cases_run`); none is tested again.
-/

namespace Tests.Sum

open Omegyu Omegyu.Dsl Omegyu.Check
open Tests.Abi (request reply utf8)

structure Order where
  price : U256
  amount : U256
  deriving Value

/-- Where an order stands. -/
inductive Status where
  /-- Not filled yet. -/
  | pending
  /-- Filled, at a time. -/
  | filled (order : Order) (time : U256)
  /-- Cancelled, for a reason. -/
  | cancelled (reason : String)
  deriving Value

/-- An enum of four. -/
inductive Side where
  | buy
  | sell
  | hold
  | skip
  deriving Value

/-- A static sum: its alternatives hold no byte string. -/
inductive Figure where
  | point
  | circle (radius : U256)
  | rect (width : U256) (height : BitVec 64)
  deriving Value

/-- Sums in a struct. -/
structure Ticket where
  side : Side
  status : Status
  deriving Value

inductive Event where
  | Sided (side : Indexed Side) (status : Status)
  | Figured (figure : Indexed Figure) (side : Side)
  deriving Events

inductive Error where
  | Stuck (status : Status) (side : Side)
  deriving Errors

/-- The tag and a full-width payload require two words.
A smaller payload shares the first word with its tag. -/
inductive Kept where
  | none
  | some (x : U256)
  deriving Storable, Value

example : (Shape.of Kept).span = 2 := rfl

/-- A sum with parameters derives for each instance of them. -/
inductive Outcome (α ε : Type) where
  | done (value : α)
  | failed (reason : ε) (code : U256)
  deriving Value

example : Ty.of (Outcome Address String)
    = .sum [.address, .tuple [.string, .u256] ["reason", "code"]] ["done", "failed"] "Outcome" :=
  rfl

example : Ty.of (Except String U256) = .sum [.string, .u256] ["error", "ok"] "Except" := rfl

example : Ty.of (Sum Bool U256) = .sum [.bool, .u256] ["inl", "inr"] "Sum" := rfl

/-- Sums as keys and as values kept whole. -/
structure State where
  counts : Side → U256
  marks : Figure → Status
  last : Status
  deriving Storable

def state : StoreOf State := Store.root _

/-- A contract that answers sums. -/
structure IEcho where
  /-- A status, as the echo sees it. -/
  echo (s : Status) : Call Status
  /-- A figure, as the echo sees it. -/
  echoFigure (f : Figure) : Call Figure
  deriving Interface

namespace Method

/-- The time of a filled order plus its price; 0 while pending, 1 once
cancelled. -/
def standing : Method .unit := .view "standing" [Status] .u256 fun (s : Status.Expr _) =>
  s.cases
    { pending := pure 0, filled := fun o t => pure (o.price + t), cancelled := fun _ => pure 1 }

/-- A case analysis of four alternatives. -/
def flip : Method .unit := .returning "flip" [Side] Side fun (s : Side.Expr _) =>
  s.cases
    { buy := pure Side.Expr.sell, sell := pure Side.Expr.buy, hold := pure Side.Expr.skip,
      skip := pure Side.Expr.hold }

/-- An enum and a sum passed through, to measure what passing costs. -/
def side : Method .unit := .returning "side" [Side] Side pure
def status : Method .unit := .returning "status" [Status] Status pure

def fill : Method .unit :=
  .returning "fill" [Order, .u256] Status fun o t => pure (Status.Expr.filled o t)
def cancel : Method .unit :=
  .returning "cancel" [.string] Status fun r => pure (Status.Expr.cancelled r)
def pending : Method .unit := .returning "pending" [] Status (pure Status.Expr.pending)
def same : Method .unit := .returning "same" [Status, Status] .bool fun x y => pure (Expr.eq x y)

def area : Method .unit := .returning "area" [Figure] .u256 fun (f : Figure.Expr _) =>
  f.cases
    { point := pure 0, circle := fun r => pure (3 * r * r), rect := fun w h => pure (w * h.resize) }

/-- A sum kept under a sum, a count under an enum, and both emitted. -/
def mark : Method .unit := .procedure "mark" [Figure, Status, Side] fun f s side => do
  state.marks[f] ≔ s
  state.last ≔ s
  state.counts[side] += 1
  Event.emit (.Figured f side)
  Event.emit (.Sided side s)

def markOf : Method .unit := .view "markOf" [Figure] Status fun f => state.marks[f].load
def last : Method .unit := .view "last" [] Status state.last.load
def count : Method .unit := .view "count" [Side] .u256 fun s => state.counts[s].load

/-- A case analysis as a statement: arms that compute nothing. -/
def tally : Method .unit := .procedure "tally" [Status, Side] fun (s : Status.Expr _) side =>
  s.cases
    { pending := pure (),
      filled := fun o _ => do state.counts[side] += o.amount,
      cancelled := fun _ => do state.counts[side] ≔ 0 }

def ticket : Method .unit :=
  .returning "ticket" [Ticket] Status fun (t : Ticket.Expr _) => pure t.status
def retick : Method .unit :=
  .returning "retick" [Ticket, Status] Ticket fun (t : Ticket.Expr _) s => pure (t.withStatus s)
def pick : Method .unit :=
  .returning "pick" [.array Status, .u256] Status fun xs i => pure (xs.item i)
def sides : Method .unit :=
  .returning "sides" [.vector Side 3, .u256] Side fun xs i => pure (xs.index i)
def figures : Method .unit := .returning "figures" [.array Figure] .u256 fun xs => pure xs.count

def refuse : Method .unit :=
  .procedure "refuse" [Status, Side] fun s side => Error.revert (.Stuck s side)

def some : Method .unit :=
  .returning "some" [.u256] (Option U256) fun x => pure (Option.Expr.some (α := U256) x)
def orZero : Method .unit :=
  .returning "orZero" [Option U256] .u256 fun (o : Option.Expr U256 _) =>
    o.cases { none := pure 0, some := pure }

def relay : Method .unit :=
  .returning "relay" [.address, Status] Status fun target s => (IEcho.Handle.mk target).echo s
def relayFigure : Method .unit :=
  .returning "relayFigure" [.address, Figure] Figure fun target f =>
    (IEcho.Handle.mk target).echoFigure f

end Method

def contract : Contract :=
  (Module.ofMethods
      [ Method.standing, Method.flip, Method.side, Method.status, Method.fill, Method.cancel,
        Method.pending, Method.same, Method.area, Method.mark, Method.markOf, Method.last,
        Method.count, Method.tally, Method.ticket, Method.retick, Method.pick, Method.sides,
        Method.figures, Method.refuse, Method.some, Method.orZero, Method.relay,
        Method.relayFigure ]).deployed
    "Sums" (declared := .of Event Error)

/-- Answers a filled order a second later, anything else as it is, as the
Solidity echo of `scripts/Interop.sol` does. -/
def honest : Contract :=
  IEcho.Impl.Given.module (ι := .unit)
      { echo s := s.cases
          { pending := pure s, filled := fun o t => pure (Status.Expr.filled o (t + 1)),
            cancelled := fun _ => pure s }
        echoFigure := pure }
    |>.deployed "Echo"

/-- Answers with words that are no encoding of a sum: a tag past the last
alternative, and a circle beside a rectangle that is not zero. -/
def liar : Contract :=
  (Module.ofMethods
    [ .returning "echo" [Status] (.vector .u256 7) fun _ =>
        pure (Expr.vector [0x20, 3, 0, 0, 0, 0xa0, 0]),
      .returning "echoFigure" [Figure] (.vector .u256 4) fun _ =>
        pure (Expr.vector [1, 5, 3, 0]) ]).deployed "Liar"

/-- Lean values as the language's. -/
def filled (price amount time : U256) : (Ty.of Status).denote :=
  toVal (Status.filled ⟨price, amount⟩ time)
def cancelled (reason : String) : (Ty.of Status).denote := toVal (Status.cancelled reason)
def pending : (Ty.of Status).denote := toVal Status.pending
def side (s : Side) : (Ty.of Side).denote := toVal s
def figure (f : Figure) : (Ty.of Figure).denote := toVal f

/-- Words as digits. -/
def hex (ws : List U256) : String := Hex.encode (wordBytes ws)

/-- A word as digits. -/
def word (n : Nat) : String := hex [BitVec.ofNat 256 n]

/-- What `cast` printed: `cast abi-encode` of a filled and a cancelled
`Status`, the tuple `(uint8, ((uint256, uint256), uint256), string)`, of a
`Figure` and of a `Side`; `cast sig` and `cast keccak` of the selector and
the events; `cast keccak` of the words an indexed `Figure` is hashed from;
and `cast calldata` of the error. -/
def wire : Test :=
  { name := "sum: an enum and sums encode as cast has them"
    check := do
      expect "a filled order" (hex (Values.encode [Status] (filled 5 6 7, ())))
        (word 0x20 ++ word 1 ++ word 5 ++ word 6 ++ word 7 ++ word 0xa0 ++ word 0)
      expect "a cancelled one" (hex (Values.encode [Status] (cancelled "no", ())))
        (word 0x20 ++ word 2 ++ word 0 ++ word 0 ++ word 0 ++ word 0xa0 ++ word 2
          ++ "6e6f000000000000000000000000000000000000000000000000000000000000")
      expect "a rectangle" (hex (Values.encode [Figure] (figure (.rect 3 4), ())))
        (word 2 ++ word 0 ++ word 3 ++ word 4)
      expect "an enum" (hex (Values.encode [Side] (side .hold, ()))) (word 2)
      expect "an option" (hex (Values.encode [Option U256] (toVal (some (9 : U256)), ())))
        (word 1 ++ word 9)
      expect "the abi names" (Ty.abiName Status) "(uint8,((uint256,uint256),uint256),string)"
      expect "an enum's" (Ty.abiName Side) "uint8"
      expect "the selector of standing" (Hex.encode (selectorBytes "standing" [Status]))
        "dad59b69"
      expect "the selector of flip" (Hex.encode (selectorBytes "flip" [Side])) "638c0637"
      expect "an event with an enum and a sum" (hex [signatureHash "Sided" Event.Sided.decl.params])
        "c80ed0bc267685805998950f24ec30002259fd89452b545ebdd4fa2298c4fb49"
      expect "an event with a static sum" (hex [signatureHash "Figured" Event.Figured.decl.params])
        "a9ebcf4665ce4a4aca9a99b803b361840aa5f92127034f2766e944081d156390"
      expect "the topic of an indexed static sum" (hex ((Ty.of Figure).topic (figure (.rect 3 4))))
        "aeb1dbceabb3bfdfc03236c3b9cd76c3ef7fa34b2d3824797cef8594edcfed5a"
      expect "the topic of an indexed enum" ((Ty.of Side).topic (side .sell)) [1]
      expect "an error with a sum and an enum" (Hex.encode (Failure.error Error.Stuck.decl
          (Values.encode Error.Stuck.decl.params (cancelled "no", side .sell, ()))).data)
        ("a70968cd" ++ word 0x40 ++ word 1 ++ word 2 ++ word 0 ++ word 0 ++ word 0 ++ word 0xa0
          ++ word 2 ++ "6e6f000000000000000000000000000000000000000000000000000000000000") }

/-- The ABI's JSON: an enum is a `uint8` declared as an enum, a sum with
words the tuple of its tag and its alternatives with words, by name. -/
def json : Test :=
  { name := "sum: the ABI's JSON has an enum's uint8 and a sum's tag and alternatives"
    check := do
      let components := json% [
        { name: "tag", type: "uint8" },
        { name: "filled", type: "tuple", components: [
          { name: "order", type: "tuple", components: [
            { name: "price", type: "uint256" }, { name: "amount", type: "uint256" }] },
          { name: "time", type: "uint256" }] },
        { name: "cancelled", type: "string" }
      ]
      Artifact.expectParams contract [
        json% { name: "", type: "uint8", internalType: "enum Side" },
        json% { name: "", type: "tuple", components: $components, internalType: "struct Status" },
        json% { name: "", type: "tuple[]", components: $components, internalType: "struct Status[]" },
        json% { name: "", type: "uint8[3]", internalType: "enum Side[3]" },
        json% { name: "side", type: "uint8", internalType: "enum Side", indexed: true }
      ] }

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
  { name := "sum: compiled code takes, returns, keeps, keys, compares and emits sums as the meaning"
    check := do
      let d ← Check.deploy contract 0xa11ce 0x5a
      let long := "a reason of more than thirty-two bytes, to take two words"
      let rect := figure (.rect 3 4)
      let tick : (Ty.of Ticket).denote := toVal (Ticket.mk .sell (.cancelled long))
      let _ ← steps d
        [ ("pending", request "standing" [Status] (pending, ()), reply .u256 0),
          ("filled", request "standing" [Status] (filled 5 6 7, ()), reply .u256 12),
          ("cancelled", request "standing" [Status] (cancelled long, ()), reply .u256 1),
          ("buy", request "flip" [Side] (side .buy, ()), reply Side (side .sell)),
          ("sell", request "flip" [Side] (side .sell, ()), reply Side (side .buy)),
          ("hold", request "flip" [Side] (side .hold, ()), reply Side (side .skip)),
          ("skip", request "flip" [Side] (side .skip, ()), reply Side (side .hold)),
          ("an enum through", request "side" [Side] (side .hold, ()), reply Side (side .hold)),
          ("a sum through", request "status" [Status] (cancelled long, ()),
            reply Status (cancelled long)),
          ("filled in code", request "fill" [Order, .u256] (toVal (Order.mk 5 6), 7, ()),
            reply Status (filled 5 6 7)),
          ("cancelled in code", request "cancel" [.string] (utf8 long, ()),
            reply Status (cancelled long)),
          ("pending in code", request "pending" [] (), reply Status pending),
          ("the same", request "same" [Status, Status] (cancelled long, cancelled long, ()),
            reply .bool true),
          ("other reasons", request "same" [Status, Status] (cancelled long, cancelled "", ()),
            reply .bool false),
          ("pending and cancelled for no reason",
            request "same" [Status, Status] (pending, cancelled "", ()), reply .bool false),
          ("other times", request "same" [Status, Status] (filled 5 6 7, filled 5 6 8, ()),
            reply .bool false),
          ("a point", request "area" [Figure] (figure .point, ()), reply .u256 0),
          ("a circle", request "area" [Figure] (figure (.circle 2), ()), reply .u256 12),
          ("a rectangle", request "area" [Figure] (rect, ()), reply .u256 12),
          ("nothing marked", request "markOf" [Figure] (rect, ()), reply Status pending),
          ("a mark", request "mark" [Figure, Status, Side] (rect, cancelled long, side .hold, ()),
            reply .unit ()),
          ("another", request "mark" [Figure, Status, Side]
            (figure (.circle 3), filled 1 2 3, side .hold, ()), reply .unit ()),
          ("the mark of a rectangle", request "markOf" [Figure] (rect, ()),
            reply Status (cancelled long)),
          ("of a circle", request "markOf" [Figure] (figure (.circle 3), ()),
            reply Status (filled 1 2 3)),
          ("of another circle", request "markOf" [Figure] (figure (.circle 4), ()),
            reply Status pending),
          ("the last", request "last" [] (), reply Status (filled 1 2 3)),
          ("a count under an enum", request "count" [Side] (side .hold, ()), reply .u256 2),
          ("under another", request "count" [Side] (side .buy, ()), reply .u256 0),
          ("a filled tally", request "tally" [Status, Side] (filled 1 40 3, side .hold, ()),
            reply .unit ()),
          ("counted", request "count" [Side] (side .hold, ()), reply .u256 42),
          ("a pending tally", request "tally" [Status, Side] (pending, side .hold, ()),
            reply .unit ()),
          ("kept", request "count" [Side] (side .hold, ()), reply .u256 42),
          ("a cancelled tally", request "tally" [Status, Side] (cancelled "", side .hold, ()),
            reply .unit ()),
          ("cleared", request "count" [Side] (side .hold, ()), reply .u256 0),
          ("a sum in a struct", request "ticket" [Ticket] (tick, ()),
            reply Status (cancelled long)),
          ("replaced", request "retick" [Ticket, Status] (tick, filled 1 2 3, ()),
            reply Ticket (toVal (Ticket.mk .sell (.filled ⟨1, 2⟩ 3)))),
          ("a sum out of an array", request "pick" [.array Status, .u256]
            ([pending, cancelled long, filled 1 2 3], 1, ()), reply Status (cancelled long)),
          ("past it", request "pick" [.array Status, .u256] ([pending], 1, ()),
            .reverted (Failure.panic 0x32).data),
          ("an enum out of a fixed array", request "sides" [.vector Side 3, .u256]
            (⟨[side .buy, side .skip, side .sell], rfl⟩, 1, ()), reply Side (side .skip)),
          ("static sums in an array", request "figures" [.array Figure]
            ([rect, figure .point, figure (.circle 1)], ()), reply .u256 3),
          ("an error with a sum", request "refuse" [Status, Side] (cancelled "no", side .sell, ()),
            .reverted (Failure.error Error.Stuck.decl
              (Values.encode Error.Stuck.decl.params (cancelled "no", side .sell, ()))).data),
          ("some", request "some" [.u256] (9, ()), reply (Option U256) (toVal (some (9 : U256)))),
          ("some, read", request "orZero" [Option U256] (toVal (some (9 : U256)), ()),
            reply .u256 9),
          ("none, read", request "orZero" [Option U256] (toVal (none : Option U256), ()),
            reply .u256 0) ] }

/-- The words of a request with one word replaced. -/
def tampered (data : ByteArray) (word : Nat) (w : U256) : ByteArray :=
  let ws := Tests.Abi.words (Hex.encode (data.extract 4 data.size))
  data.extract 0 4 ++ wordBytes (ws.set word w)

def refusedData : Test :=
  { name := "sum: the encodings of sums the decoder refuses, in call data, on both sides"
    check := do
      let d ← Check.deploy contract 0xa11ce 0x5b
      let filledReq := request "standing" [Status] (filled 5 6 7, ())
      let cancelledReq := request "standing" [Status] (cancelled "no", ())
      let rectReq := request "area" [Figure] (figure (.rect 3 4), ())
      let figuresReq := request "figures" [.array Figure] ([figure (.circle 1), figure .point], ())
      let _ ← steps d
        [ ("an enum's tag past the last", tampered (request "flip" [Side] (side .buy, ())) 0 4,
            refused),
          ("the last tag", tampered (request "flip" [Side] (side .buy, ())) 0 3,
            reply Side (side .hold)),
          ("a sum's tag past the last", tampered filledReq 1 3, refused),
          ("pending, beside a filled order", tampered filledReq 1 0, refused),
          ("cancelled, beside a filled order", tampered filledReq 1 2, refused),
          ("pending, beside a reason", tampered cancelledReq 1 0, refused),
          ("cancelled, its order's price not zero", tampered cancelledReq 2 1, refused),
          ("a static sum's tag past the last", tampered rectReq 0 3, refused),
          ("a circle beside a rectangle", tampered rectReq 0 1, refused),
          ("a height of 65 bits", tampered rectReq 3 (2 ^ 64), refused),
          ("a point beside a circle in an array", tampered figuresReq 2 0, refused),
          ("a tag past the last in an array", tampered figuresReq 4 7, refused),
          ("none beside a value", tampered (request "orZero" [Option U256]
            (toVal (some (9 : U256)), ())) 0 0, refused) ] }

def calls : Test :=
  { name := "sum: a sum passed to another contract and returned, and lies refused"
    check := do
      let mut net ← Net.new.deploy contract 0xa11ce 0x5c ()
      net ← net.deploy honest 0xa11ce 0x3e ()
      net ← net.deploy liar 0xa11ce 0x11e ()
      let relay := Method.relay.sig
      let relayFigure := Method.relayFigure.sig
      let (_, r) ← net.call 0xa11ce 0x5c relay (0x3e, filled 5 6 7, ())
      expect "a filled order a second later" r (.returned (wordBytes (Values.encode [Status]
        (filled 5 6 8, ()))))
      let (_, r) ← net.call 0xa11ce 0x5c relay (0x3e, cancelled "no", ())
      expect "a cancelled one as it was" r (.returned (wordBytes (Values.encode [Status]
        (cancelled "no", ()))))
      let (_, r) ← net.call 0xa11ce 0x5c relayFigure (0x3e, figure (.rect 3 4), ())
      expect "a static sum back" r (.returned (wordBytes (Values.encode [Figure]
        (figure (.rect 3 4), ()))))
      let (_, r) ← net.call 0xa11ce 0x5c relay (0x11e, pending, ())
      expect "a tag past the last, returned" r refused
      let (_, r) ← net.call 0xa11ce 0x5c relayFigure (0x11e, figure .point, ())
      expect "a circle beside a rectangle, returned" r refused }

/-! ## What is refused before it runs -/

namespace Refused

-- A case analysis without an arm for `cancelled`.
/-- error: Fields missing: `cancelled` -/
#guard_msgs (substring := true) in
example {V : Ty → Type} (s : Status.Expr V) : Code V .unit (Expr V .u256) :=
  s.cases { pending := pure 0, filled := fun _ t => pure t }

-- A value of a fourth alternative of a sum of three: no member is past the
-- last.
/--
error: Application type mismatch: The argument
  Member.here
has type
  Member (?m.17 :: ?m.18) ?m.17
but is expected to have type
  Member [] ?m.15
in the application
  Member.here.there
-/
#guard_msgs in
example {V : Ty → Type} : Status.Expr V :=
  .un (.inj (.there (.there (.there .here)))) (.const (τ := .unit) ())

end Refused

def tests : List Test := [wire, json, compiled, refusedData, calls]

end Tests.Sum
