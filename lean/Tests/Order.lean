import Omegyu.Check
import Omegyu.Dsl.Notation
import Omegyu.Std.ERC.Interfaces.ERC20
import Tests.Order.Actions
import Tests.Unit

/-!
# Which failure comes first

Where a statement computes several expressions, the meaning computes them
in a fixed order, so when two of them fail the first one's failure is the
call's.  Each method here has two expressions that can fail differently, a
division by zero (`Panic(0x12)`) and a sum out of range (`Panic(0x11)`),
in each order.  The compiled code must fail as the meaning does.
-/

namespace Tests.Order

open Omegyu Omegyu.Dsl Omegyu.Check Omegyu.Std

/-- What the methods keep. -/
structure State where
  kept : U256 → U256
  deriving Storable

/-- Events with an indexed parameter first and last. -/
inductive Event where
  | Both (key : Indexed U256) (value : U256)
  | Sides (value : U256) (key : Indexed U256)
  deriving Events

variable {V : Ty → Type}

def state : StoreOf State := Store.root _

/-- Fails with `Panic(0x12)` when `y` is zero. -/
def quotient (x y : Expr V .u256) : Expr V .u256 := x / y

/-- Fails with `Panic(0x11)` when `x` is beyond half the range. -/
def double (x : Expr V .u256) : Expr V .u256 := x + x

/-- An address that fails to compute when `y` is zero. -/
def target (y : Expr V .u256) : Expr V .address :=
  .un .uintToAddress ((1 : Expr V .u160) / y.resize)

/-- What a call with ether asks. -/
structure ITake where
  /-- The argument plus the ether. -/
  take (x : U256) : Payable U256
  deriving Interface

/-- The contract at an address, called with ether. -/
def take (target : Expr V .address) (amount : Expr V .u256) : ITake.Handle.Paying V :=
  ITake.Handle.paying ⟨target⟩ amount

/-- The token at an address. -/
def token (target : Expr V .address) : IERC20.Handle V := ⟨target⟩

/-- Each method takes `x` and `y`; with `x` large and `y` zero both of its
expressions fail. -/
def methods : List (Method .unit) :=
  [ .view "operands" [.u256, .u256] .u256 fun x y => do return quotient x y + double x,
    .view "operandsBack" [.u256, .u256] .u256 fun x y => do return double x + quotient x y,
    .view "nested" [.u256, .u256] .u256 fun x y => do
      return (double x - quotient x y) * (quotient x y + double x),
    .procedure "store" [.u256, .u256] fun x y => do state.kept[quotient x y] ≔ double x,
    .procedure "storeBack" [.u256, .u256] fun x y => do state.kept[double x] ≔ quotient x y,
    .procedure "event" [.u256, .u256] fun x y => Event.emit (.Both (quotient x y) (double x)),
    .procedure "eventBack" [.u256, .u256] fun x y => Event.emit (.Both (double x) (quotient x y)),
    .procedure "eventSides" [.u256, .u256] fun x y =>
      Event.emit (.Sides (quotient x y) (double x)),
    .procedure "eventSidesBack" [.u256, .u256] fun x y =>
      Event.emit (.Sides (double x) (quotient x y)),
    .procedure "call" [.u256, .u256] fun x y => do
      let _ ← (token (target y)).transfer 0 (double x)
      return,
    .view "callView" [.u256, .u256] .u256 fun x y => do
      let held ← (token (target y)).balanceOf (.un .uintToAddress (double x).resize)
      -- `x` is read from under what the call left.
      return held + x,
    .view "peek" [.u256] .u256 fun key => state.kept[key].load,
    .procedure "send" [.u256, .u256] fun x y => do sendEther (target y) (double x),
    .procedure "sendBack" [.u256, .u256] fun x y => do
      sendEther (.un .uintToAddress (double x).resize) (quotient x y),
    .procedure "sendOne" [.u256, .u256] fun x y => do sendEther caller (quotient x y),
    .procedure "payTarget" [.u256, .u256] fun x y => do
      let _ ← (take (target y) (double x)).take 0
      return,
    .procedure "payArgs" [.u256, .u256] fun x y => do
      let _ ← (take caller (double x)).take (quotient x y)
      return,
    .procedure "payArgsBack" [.u256, .u256] fun x y => do
      let _ ← (take caller (quotient x y)).take (double x)
      return,
    .returning "payAll" [.u256, .u256] .u256 fun x y => do
      let taken ← (take (target y) (quotient x y)).take (double x)
      -- `x` is read from under what the call left.
      return taken + x,
    .returning "payOne" [.u256, .u256] .u256 fun x y => (take (target y) x).take 5,
    .view "holds" [.address] .u256 fun account => etherOf account ]

def contract : Contract :=
  (Module.ofMethods methods).deployed "Order"
    (receive := Receiver.ofCode (pure ())) (declared := .of Event Empty)

def word (n : Nat) : U256 := BitVec.ofNat 256 n

def panic (code : Nat) : Ended := .reverted (calldata "Panic" [.u256] [word code])

def sender : Address := 0xa11ce

def large : Nat := 2 ^ 255

def invoke (d : Deployed) (name : String) (x y : Nat) : Except String (Deployed × Ended) :=
  call d sender (calldata name [.u256, .u256] [word x, word y])

def first : Test :=
  { name := "order: of two expressions that fail, the first one's failure is the call's"
    check := do
      let d ← deploy contract sender 0x04de4
      let expected : List (String × Nat) :=
        [ ("operands", 0x12), ("operandsBack", 0x11), ("nested", 0x11), ("store", 0x12),
          ("storeBack", 0x11), ("event", 0x12), ("eventBack", 0x11), ("eventSides", 0x12),
          ("eventSidesBack", 0x11), ("call", 0x12), ("callView", 0x12), ("send", 0x12),
          ("sendBack", 0x11), ("payTarget", 0x12), ("payArgs", 0x11), ("payArgsBack", 0x12),
          ("payAll", 0x12) ]
      for (name, code) in expected do
        let (_, r) ← invoke d name large 0
        expect name r (panic code) }

def working : Test :=
  { name := "order: the same statements do their work when nothing fails"
    check := do
      let d ← deploy contract sender 0x04de4
      let (d, r) ← invoke d "operands" 12 4
      expect "operands" r (.returned (wordBytes [word 27]))
      let (d, r) ← invoke d "nested" 12 4
      expect "nested" r (.returned (wordBytes [word (21 * 27)]))
      let (d, _) ← invoke d "store" 12 4
      let (d, r) ← call d sender (calldata "peek" [.u256] [word 3])
      expect "the word stored under the quotient" r (.returned (wordBytes [word 24]))
      let (d, _) ← invoke d "storeBack" 12 4
      let (d, r) ← call d sender (calldata "peek" [.u256] [word 24])
      expect "the word stored under the double" r (.returned (wordBytes [word 3]))
      let (d, _) ← invoke d "event" 12 4
      let (d, _) ← invoke d "eventBack" 12 4
      let (d, _) ← invoke d "eventSides" 12 4
      let (d, _) ← invoke d "eventSidesBack" 12 4
      expect "the events" d.world.logs.size 4
      -- One of the two fails: the other order of computing is taken.
      let (d, r) ← invoke d "operands" 12 0
      expect "a zero divisor alone" r (panic 0x12)
      let (d, r) ← invoke d "store" large 4
      expect "a sum out of range alone" r (panic 0x11)
      -- Ether sent alone is taken, then sent on: 3 wei to the caller.
      let (d, r) ← call d sender .empty (word 100)
      expect "ether sent alone" r (.returned .empty)
      let (d, r) ← invoke d "sendOne" 12 4
      expect "ether sent on" r (.returned .empty)
      expect "the ether left" (d.world.account d.address).balance (word 97)
      expect "the ether left, in the meaning" d.state.balance (word 97)
      let (d, r) ← invoke d "sendOne" 12 0
      expect "a zero divisor in the amount" r (panic 0x12)
      let (d, r) ← invoke d "sendOne" 98 1
      expect "more ether sent than is held" r (.reverted .empty)
      let (d, r) ← call d sender (calldata "holds" [.address] [word 0x04de4])
      expect "its own ether, by its address" r (.returned (wordBytes [word 97]))
      let (d, r) ← call d sender (calldata "holds" [.address] [word 0xa11ce])
      expect "the caller's ether" r (.returned (wordBytes [word 3]))
      let (d, r) ← invoke d "send" 2 1
      expect "ether sent to a computed account" r (.returned .empty)
      expect "that account's ether" (d.world.account 1).balance (word 4)
      expect "that account's ether, in the meaning" (d.state.holds d.address 1) (word 4)
      -- Data too short to name a method is not ether sent alone.
      let (_, r) ← call d sender (ByteArray.mk #[1, 2]) (word 1)
      expect "two bytes of data" r (.reverted .empty) }

/-- A callee that answers the calls: a balance of 41 for everyone, a
transfer that succeeds, and its argument plus the ether it is sent. -/
def callee : Contract :=
  (Module.ofMethods
    [ .view "balanceOf" [.address] .u256 fun _ => do return 41,
      .returning "transfer" [.address, .u256] .bool fun _ _ => do return true,
      .returning "take" [.u256] .u256 (fun x => do return x + callvalue) (payable := true)
    ]).deployed
    "Callee"

def asked : Test :=
  { name := "order: a call whose target is computed first returns what the callee returned"
    check := do
      -- With `y` one the target is the account 1, where the callee is.
      let order : Address := 0x04de4
      let net ← Net.new.deploy callee sender 1 ()
      let net ← net.deploy contract sender order ()
      let (net, r) ← net.send sender order
        { name := "callView", params := [.u256, .u256], result := .u256 } [word 3, word 1]
      expect "the balance, plus x" r (.returned (wordBytes [word 44]))
      let (net, r) ← net.send sender order { name := "call", params := [.u256, .u256] }
        [word 0, word 1]
      expect "a transfer" r (.returned .empty)
      -- The target and the ether wait under the call: 3 wei go with it,
      -- the callee answers 6 + 3, and `x` is still where it was.
      let net := net.fund sender 10
      let (net, _) ← net.pay sender order 10
      let (net, r) ← net.send sender order
        { name := "payAll", params := [.u256, .u256], result := .u256 } [word 3, word 1]
      expect "what the callee took, plus x" r (.returned (wordBytes [word 12]))
      expect "the callee's ether" (net.world.account 1).balance (word 3)
      expect "the ether left" (net.world.account order).balance (word 7)
      -- The ether computed where the call wants it.
      let (net, r) ← net.send sender order
        { name := "payOne", params := [.u256, .u256], result := .u256 } [word 2, word 1]
      expect "what the callee took" r (.returned (wordBytes [word 7]))
      expect "the callee's ether after" (net.world.account 1).balance (word 5) }

def tests : List Test := [first, working, asked, Actions.sequencing]

end Tests.Order
