import Omegyu.Check
import Omegyu.Compile.Abi
import Omegyu.Logic.Storable
import Omegyu.Std.ERC.ERC20
import Tests.Abi

/-!
# A contract written as Lean declarations

A book of accounts whose storage is a Lean structure three levels deep: a
mapping from addresses to accounts, each holding a list of orders, a
mapping of two keys, an inductive with a structure as one alternative's
payload, and a parametric pair.  Its events and errors are inductives; a
structure in transient storage keeps what one transaction touched; and a
second root holds two instances of the ERC-20 part, one at a field and
one under each key of a mapping.

The contract runs as compiled code against its meaning call by call; the
meaning's storage is read back as the Lean structure, leaf by leaf, around
each write.  The ABI is pinned with its parameter names.  Then the derives'
refusals are pinned with their messages, and each generated declaration is
checked to have its author's declaration range and documentation.
-/

namespace Tests.Surface

open Omegyu Omegyu.Dsl Omegyu.Check Omegyu.Std
open Tests.Abi (request reply)

/-- An order on the book. -/
structure Order where
  /-- What one unit costs. -/
  price : U256
  amount : U256
  deriving Storable, Value

/-- Two things side by side, whatever they are. -/
structure Pair (α β : Type) where
  /-- The thing on the left. -/
  first : α
  second : β
  deriving Storable

/-- Where an account stands. -/
inductive Status where
  | idle
  /-- Trading, on its last order. -/
  | active (last : AtSlot 0 Order)
  | closed (time : U256) (by_ : Address)
  deriving Storable

/-- An account: what it holds, its orders, a limit for each asset and
side, where it stands and two marks. -/
structure Account where
  balance : U256
  orders : List Order
  /-- The most an order may be, for an asset and a side, buying or not. -/
  limits : Address → Bool → U256
  status : Status
  marks : Pair U256 Bool
  deriving Storable

/-- The book's storage. -/
structure State where
  total : U256
  /-- Each address's account. -/
  accounts : Address → Account
  deriving Storable

/-- What one transaction keeps: who placed an order in it. -/
structure Scratch where
  placers : List Address
  deriving Storable

/-- Two instances of the ERC-20 part: one at a field, one under each key. -/
structure Pools where
  main : ERC20.State
  books : U256 → ERC20.State
  deriving Storable

/-- The book's events, and the token part's. -/
inductive Event where
  /-- An order placed. -/
  | Placed (owner : Indexed Address) (price : Indexed U256) (amount : U256)
  | Limited (owner : Indexed Address) (asset : Address) (buy : Bool) (limit : U256)
  | token (e : ERC20.Event)
  deriving Events

/-- The book's errors, and the token part's. -/
inductive Error where
  /-- An order beyond the account's limit. -/
  | OverLimit (owner : Address) (limit wanted : U256)
  | token (e : ERC20.Error)
  deriving Errors

def state : StoreOf State := Store.root _

def scratch : StoreOf Scratch := Store.root _ .transient

def pools : StoreOf Pools := Store.root _

namespace Method

def setLimit : Method .unit :=
  .procedure "setLimit" [.address, .bool, .u256] fun asset buy limit => do
    state.accounts[caller].limits[asset][buy] ≔ limit
    Event.emit (.Limited caller asset buy limit)

/-- Places an order within the account's limit to buy the asset `0`. -/
def place : Method .unit := .procedure "place" [Order] fun (o : Order.Expr _) => do
  let account := state.accounts[caller]
  let limit ← account.limits[0][(true : Expr _ .bool)].load
  require o.amount ≤ limit else Error.revert (.OverLimit caller limit o.amount)
  let kept ← account.orders.grow
  kept.price ≔ o.price
  kept.amount ≔ o.amount
  let last := ((← account.status.select Status.active.alt).as Status.active.Payload).last
  last.price ≔ o.price
  last.amount ≔ o.amount
  account.balance += o.amount
  state.total += o.amount
  scratch.placers.push caller
  Event.emit (.Placed caller o.price o.amount)

def close : Method .unit := .procedure "close" [.u256] fun time => do
  let closed := (← state.accounts[caller].status.select Status.closed.alt).as Status.closed.Payload
  closed.time ≔ time
  closed.by_ ≔ caller

def mark : Method .unit := .procedure "mark" [.u256, .bool] fun x b => do
  state.accounts[caller].marks.first ≔ x
  state.accounts[caller].marks.second ≔ b

def priceAt : Method .unit := .view "priceAt" [.address, .u256] .u256 fun who i => do
  (← state.accounts[who].orders.at i).price.load

/-- The last order's price while active, the time once closed, else 0. -/
def standing : Method .unit := .view "standing" [.address] .u256 fun who =>
  state.accounts[who].status.cases
    (fun _ => pure 0, fun p => (p.as Status.active.Payload).last.price.load,
      fun p => (p.as Status.closed.Payload).time.load, ())

def placers : Method .unit := .view "placers" [] .u256 scratch.placers.length

def mintMain : Method .unit := .procedure "mintMain" [.address, .u256] (ERC20.mint pools.main)

def mintIn : Method .unit := .procedure "mintIn" [.u256, .address, .u256] fun book to amount =>
  ERC20.mint pools.books[book] to amount

def moveIn : Method .unit := .procedure "moveIn" [.u256, .address, .u256] fun book to amount =>
  ERC20.move {} pools.books[book] caller to amount

end Method

def contract : Contract :=
  (Module.ofMethods
      [ Method.setLimit, Method.place, Method.close, Method.mark, Method.priceAt,
        Method.standing, Method.placers, Method.mintMain, Method.mintIn, Method.moveIn ]).deployed
    "Book" (declared := .of Event Error)

/-! ## Compiled code against the meaning, the view read back -/

def alice : Address := 0xa11ce
def bob : Address := 0xb0b
def asset : Address := 0xa55e7

def done : Ended := reply .unit ()

/-- What the meaning's storage holds as the book's structure. -/
def view (d : Deployed) : State := d.state.root State

/-- Calls on both sides, in order, each ending as expected. -/
def steps (d : Deployed) : List (Address × ByteArray × Ended) → Except String Deployed
  | [] => pure d
  | (sender, data, expected) :: rest => do
    let (d, ended) ← call d sender data
    expect s!"a call by {sender}" ended expected
    steps d rest

/-- The leaves of an account that the scenario looks at. -/
def leaves (a : Account) : List U256 :=
  [a.balance, a.limits asset true, a.limits asset false, a.limits 0 true, a.limits 0 false,
    a.marks.first, if a.marks.second then 1 else 0, BitVec.ofNat 256 a.orders.length]

def book : Test :=
  { name := "surface: a nested state, compiled against its meaning and read back as Lean values"
    check := do
      let d ← deploy contract alice 0xb00c
      let before := view d
      -- One write: the leaf at (alice, asset, buy) and no other.
      let d ← steps d [(alice, request "setLimit" [.address, .bool, .u256] (asset, true, 7, ()),
        done)]
      let after := view d
      expect "the leaf written" (after.accounts alice |>.limits asset true) 7
      expect "alice's other leaves"
        ((leaves (after.accounts alice)).set 1 0) (leaves (before.accounts alice))
      expect "bob's leaves" (leaves (after.accounts bob)) (leaves (before.accounts bob))
      expect "the total" after.total before.total
      let d ← steps d
        [ (alice, request "setLimit" [.address, .bool, .u256] (0, true, 100, ()), done),
          (alice, request "place" [Order] ((30, 40, ()), ()), done),
          (alice, request "place" [Order] ((31, 60, ()), ()), done),
          (alice, request "place" [Order] ((32, 101, ()), ()),
            .reverted (Failure.error Error.OverLimit.decl [0xa11ce, 100, 101]).data),
          (alice, request "priceAt" [.address, .u256] (alice, 1, ()), reply .u256 31),
          (alice, request "priceAt" [.address, .u256] (alice, 2, ()),
            .reverted (Failure.panic 0x32).data),
          (bob, request "standing" [.address] (alice, ()), reply .u256 31),
          (bob, request "standing" [.address] (bob, ()), reply .u256 0),
          (alice, request "mark" [.u256, .bool] (9, true, ()), done) ]
      let v := view d
      let account := v.accounts alice
      expect "the orders, read back" (account.orders.map fun o => (o.price, o.amount))
        [(30, 40), (31, 60)]
      expect "the balance" account.balance 100
      expect "the total" v.total 100
      expect "the marks" (account.marks.first, account.marks.second) (9, true)
      match account.status with
      | .active last => expect "the last order" (last.price, last.amount) (31, 60)
      | _ => throw "alice is not active"
      expect "bob's account untouched" (leaves (v.accounts bob)) (leaves (before.accounts bob))
      let d ← steps d [(alice, request "close" [.u256] (1234, ()), done),
        (bob, request "standing" [.address] (alice, ()), reply .u256 1234)]
      match (view d).accounts alice |>.status with
      | .closed time by_ => expect "closed" (time, by_) (1234, alice)
      | _ => throw "alice is not closed"
      expect "the orders kept" ((view d).accounts alice |>.orders.length) 2 }

def instances : Test :=
  { name := "surface: two instances of the ERC-20 part, at a field and under keys"
    check := do
      let d ← deploy contract alice 0xb00d
      let d ← steps d
        [ (alice, request "mintMain" [.address, .u256] (alice, 5, ()), done),
          (alice, request "mintIn" [.u256, .address, .u256] (1, alice, 7, ()), done),
          (alice, request "mintIn" [.u256, .address, .u256] (2, alice, 11, ()), done),
          (alice, request "moveIn" [.u256, .address, .u256] (1, bob, 3, ()), done),
          (alice, request "moveIn" [.u256, .address, .u256] (2, bob, 12, ()),
            .reverted (Failure.error ERC20.Error.ERC20InsufficientBalance.decl
              [0xa11ce, 11, 12]).data) ]
      let p := d.state.root Pools
      expect "the field's instance" (p.main.balances alice, p.main.totalSupply) (5, 5)
      expect "book 1" (p.books 1 |>.balances alice, p.books 1 |>.balances bob) (4, 3)
      expect "book 2" (p.books 2 |>.balances alice, p.books 2 |>.totalSupply) (11, 11)
      expect "book 3, never written" (p.books 3 |>.totalSupply) 0
      expect "the transfer events" d.world.logs.size 4 }

def transient : Test :=
  { name := "surface: a transient structure holds within one transaction only"
    check := do
      let net ← Net.new.deploy contract alice 0xb00e ()
      let (net, _) ← net.call alice 0xb00e Method.setLimit.sig (0, true, 10, ())
      let (net, r) ← net.call alice 0xb00e Method.place.sig ((1, 2, ()), ())
      expect "an order" r done
      let (_, r) ← net.call alice 0xb00e Method.placers.sig ()
      expect "the placers in the next transaction" r (reply .u256 0) }

/-! ## The ABI, with the names of the fields -/

def abiInventory : Test :=
  { name := "ABI: event and error field names"
    check := do
      let expected := json% [
        { type: "event", name: "Limited", inputs: [{ name: "owner", type: "address", indexed: true },
          { name: "asset", type: "address", indexed: false },
          { name: "buy", type: "bool", indexed: false },
          { name: "limit", type: "uint256", indexed: false }], anonymous: false },
        { type: "event", name: "Placed", inputs: [{ name: "owner", type: "address", indexed: true },
          { name: "price", type: "uint256", indexed: true },
          { name: "amount", type: "uint256", indexed: false }], anonymous: false },
        { type: "event", name: "Transfer", inputs: [{ name: "from", type: "address", indexed: true },
          { name: "to", type: "address", indexed: true },
          { name: "value", type: "uint256", indexed: false }], anonymous: false },
        { type: "error", name: "OverLimit", inputs: [{ name: "owner", type: "address" },
          { name: "limit", type: "uint256" },
          { name: "wanted", type: "uint256" }] },
        { type: "error", name: "ERC20InvalidReceiver", inputs: [{ name: "receiver", type: "address" }] },
        { type: "error", name: "ERC20InsufficientBalance", inputs: [{ name: "sender", type: "address" },
          { name: "balance", type: "uint256" },
          { name: "needed", type: "uint256" }] },
        { type: "error", name: "ERC20InvalidSender", inputs: [{ name: "sender", type: "address" }] }
      ]
      let entries ← (Compile.abi contract).getArr?
      let effects := entries.filter fun e =>
        [.str "event", .str "error"].contains (e.getObjValD "type")
      expect "events and errors" (.arr effects : Lean.Json) expected }

/-- An order as a parameter is a tuple whose components are its fields. -/
example : Ty.of Order = .tuple [.u256, .u256] ["price", "amount"] := rfl

/-- A log reads back as the author's constructor, a part's included. -/
example : (Events.read Event ⟨Event.Placed.decl, (0xa11ce, 30, 40, ())⟩).map
    (fun | .Placed o p x => some (show Address from o, show U256 from p, x) | _ => none)
    = some (some (0xa11ce, 30, 40)) := by decide +kernel

example : (Events.read Event ⟨ERC20.Event.Transfer.decl, (1, 2, 3, ())⟩).map
    (fun | .token (.Transfer a b x) => some (show Address from a, show Address from b, x)
         | _ => none)
    = some (some (1, 2, 3)) := by decide +kernel

/-- A failure reads back as the author's constructor. -/
example : (Errors.read Error (.error Error.OverLimit.decl [0xa11ce, 100, 101])).map
    (fun | .OverLimit o l w => some (o, l, w) | _ => none)
    = some (some (0xa11ce, 100, 101)) := by decide +kernel

/-! ## One write, one leaf, in the kernel

What the scenario above checks of one run, for every state, every place of
the book's state and every key: the derived `simp` lemmas take each field
to its place, and the laws of `Omegyu/Logic/Storable.lean` keep the fields
not written and update the mappings at the keys written. -/

section Leaf

variable (s : Omegyu.State) (p : Place (Shape.of State)) (a x : Address) (b : Bool) (v : U256)

/-- The place of the account of `a` in the book's state at `p`. -/
def accountAt : Place (Shape.of Account) := p.snd.get (toVal a)

/-- The place of the limit of the account of `a`, for the asset `x` and the
side `b`, in the book's state at `p`. -/
def limitAt : Place (.value .u256) :=
  ((accountAt p a).snd.snd.fst.get (toVal x)).get (toVal b)

/-- A write at the limit of an account for an asset and a side changes the
book's state in that leaf alone: the account's limits, as a Lean function,
at that asset and side.  The total, the other accounts and the account's
balance, orders, status and marks are kept. -/
theorem one_leaf :
    (s.set (limitAt p a x b) v).as State p
      = { s.as State p with
          accounts := Function.update (s.as State p).accounts a
            { (s.as State p).accounts a with
              limits := Function.update ((s.as State p).accounts a).limits x
                (Function.update (((s.as State p).accounts a).limits x) b v) } } := by
  have inSide : (limitAt p a x b).Within
      (((accountAt p a).snd.snd.fst.get (toVal x)).get (toVal b)) := Place.Within.refl _
  have inAsset := inSide.trans (Place.within_get _ _)
  have inLimits := inAsset.trans (Place.within_get _ _)
  have inRest := inLimits.trans (Place.within_fst _)
  have inTail := inRest.trans (Place.within_snd _)
  have inAccount := inTail.trans (Place.within_snd _)
  have same : (s.set (limitAt p a x b) v).as U256
      (((accountAt p a).snd.snd.fst.get (toVal x)).get (toVal b)) = v :=
    State.as_set_same (α := U256) (τ := .u256) s v (Ty.fits_of_static .u256 v rfl)
  have account : (s.set (limitAt p a x b) v).as Account (accountAt p a)
      = { (s.as State p).accounts a with
          limits := Function.update ((s.as State p).accounts a).limits x
            (Function.update (((s.as State p).accounts a).limits x) b v) } := by
    let q := accountAt p a
    have eta : ∀ t : Account, t = ⟨t.balance, t.orders, t.limits, t.status, t.marks⟩ :=
      fun _ => rfl
    rw [eta ((s.set (limitAt p a x b) v).as Account q), Account.as_balance,
      Account.as_orders, Account.as_limits, Account.as_status, Account.as_marks,
      State.as_set_of_not_within s v q.fst fun inside =>
        Place.not_within_fst_snd inside inTail,
      State.as_set_of_not_within s v q.snd.fst fun inside =>
        Place.not_within_fst_snd inside inRest,
      State.as_set_of_not_within s v q.snd.snd.snd.fst fun inside =>
        Place.not_within_fst_snd inLimits (inside.trans (Place.within_fst _)),
      State.as_set_of_not_within s v q.snd.snd.snd.snd fun inside =>
        Place.not_within_fst_snd inLimits (inside.trans (Place.within_snd _)),
      State.as_set_get s v (k := x) rfl inAsset, State.as_set_get s v (k := b) rfl inSide, same]
    rfl
  have account' : (s.set (limitAt p a x b) v).as Account (p.snd.get (toVal a)) = _ := account
  have eta : ∀ t : State, t = ⟨t.total, t.accounts⟩ := fun _ => rfl
  rw [eta ((s.set (limitAt p a x b) v).as State p), State.as_total, State.as_accounts,
    State.as_set_of_not_within s v p.fst fun inside =>
      Place.not_within_fst_snd inside (inAccount.trans (Place.within_get _ _)),
    State.as_set_get s v (k := a) rfl inAccount, account']
  rfl

end Leaf

/-- A polymorphic declaration contributes the specialization in Type. -/
structure Lifted.{u} (α : Type u) where
  x : α
  deriving Storable

example : Shape.of (Lifted (U64 × U64)) = Shape.of (Lifted (Pair U64 U64)) := by
  decide +kernel
example : (Shape.of (Lifted (U64 × U64))).span = 1 := rfl

/-! ## What the derives refuse -/

namespace Refused

/-- A mapping as an event's parameter. -/
inductive Mapped where
  | Sent (to : Address → U256)

/--
error: deriving Events: the field `to` of `Tests.Surface.Refused.Mapped.Sent` is of `Address →
  U256`, which is no value of the language, so it cannot be a parameter: a mapping, a list
  kept in storage or a structure without `Value` is none
-/
#guard_msgs (whitespace := lax) in
deriving instance Events for Mapped

/-- A field of a type with no instance. -/
structure Counted where
  count : Nat

/--
error: deriving Storable: the field `count` of `Tests.Surface.Refused.Counted.mk` is of `Nat`,
  which has no `Storable` instance: a field holds a value of the language, a function to a
  storable type, a list, a pair, or a structure or inductive deriving `Storable`
-/
#guard_msgs (whitespace := lax) in
deriving instance Storable for Counted

/-- A mapping whose key is not a value. -/
structure Keyed where
  byCount : Nat → U256

/--
error: deriving Storable: the field `byCount` of `Tests.Surface.Refused.Keyed.mk` is a mapping
  whose key `Nat` is no value of the language: a key is a value, never a mapping
-/
#guard_msgs (whitespace := lax) in
deriving instance Storable for Keyed

/-- Direct recursive fields get a finite node layout. -/
inductive Tree where
  | leaf
  | node (left right : Tree)
  deriving Storable, Value

example : Shape.of Tree = .list (.value .u256) := rfl

structure Nest where
  kids : List Nest

inductive Chain where
  | link (next : Address → Chain)

deriving instance Storable for Nest

example : Shape.of Nest = .list (.value .u256) := rfl

/--
error: deriving Storable: recursive field `next` of `Tests.Surface.Refused.Chain.link` is a mapping.
  A mapping has no enumerable keys for a finite traversal
-/
#guard_msgs (whitespace := lax) in
deriving instance Storable for Chain

/-- A proof as a field, and a field whose type depends on another. -/
structure Proved where
  count : U256
  positive : count ≠ 0

structure Sized where
  size : Nat
  items : Vector U256 size

/--
error: deriving Storable: the field `positive` of `Tests.Surface.Refused.Proved.mk` is a proof,
  which has no value to keep
-/
#guard_msgs (whitespace := lax) in
deriving instance Storable for Proved

/--
error: deriving Storable: the field `items` of `Tests.Surface.Refused.Sized.mk` depends on
  another field
-/
#guard_msgs (whitespace := lax) in
deriving instance Storable for Sized

inductive Flagged : Bool → Type where
  | on : Flagged true

/--
error: deriving Storable: `Tests.Surface.Refused.Flagged` has indices; only parameters are
  allowed
-/
#guard_msgs (whitespace := lax) in
deriving instance Storable for Flagged

/-- An inductive without constructors as a value. -/
inductive Never where

/--
error: deriving Value: `Tests.Surface.Refused.Never` has no constructor, so no value
-/
#guard_msgs (whitespace := lax) in
deriving instance Value for Never

/-- An event the contract emits but does not declare. -/
def silent : Method .unit := .procedure "silent" [] (Event.emit (.Placed 0 0 0))

/--
error: The code of this contract emits `Placed`, which is not among the events it declares. Add
the event to the declared ones, or leave `declared` out to declare what the code emits.
-/
#guard_msgs in
example : Contract :=
  (Module.ofMethods [silent]).deployed "Silent" (declared := .of Empty Empty)

end Refused

/-! ## Each generated declaration at its author's -/

open Lean in
/-- The generated declarations, the author's they stand for, and whether
they share its documentation: a field's and a constructor's mirrors do,
the others have their own. -/
def linked : List (Name × Name × Bool) :=
  [ (``State.At, ``State, false), (``State.At.accounts, ``State.accounts, true),
    (``State.as_accounts, ``State.accounts, false), (``Account.At.limits, ``Account.limits, true),
    (``Status.active.alt, ``Status.active, false), (``Order.Expr, ``Order, false),
    (``Order.Expr.price, ``Order.price, true), (``Order.Expr.withPrice, ``Order.price, false),
    (``Event.Expr.Placed, ``Event.Placed, true), (``Event.Placed.decl, ``Event.Placed, false),
    (``Event.emit, ``Event, false), (``Error.Expr.OverLimit, ``Error.OverLimit, true),
    (``Error.revert, ``Error, false), (``Pair.At.first, ``Pair.first, true) ]

open Lean in
/-- info: 14 declarations at their author's -/
#guard_msgs in
#eval show CoreM Unit from do
  for (generated, source, shared) in linked do
    let some g ← findDeclarationRanges? generated | throwError "{generated} has no range"
    let some s ← findDeclarationRanges? source | throwError "{source} has no range"
    unless g.range.pos == s.range.pos && g.selectionRange.pos == s.selectionRange.pos do
      throwError "{generated} is not at {source}"
    let doc ← findDocString? (← getEnv) generated
    if doc.isNone then throwError "{generated} has no documentation"
    if shared && doc != (← findDocString? (← getEnv) source) then
      throwError "{generated} has not the documentation of {source}"
  IO.println s!"{linked.length} declarations at their author's"

def tests : List Test := [book, instances, transient, abiInventory]

end Tests.Surface
