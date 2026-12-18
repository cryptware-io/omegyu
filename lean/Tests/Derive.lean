import Omegyu.Check
import Omegyu.Compile.Abi
import Omegyu.Std.Security.Deadline
import Omegyu.Std.ERC.ERC20
import Omegyu.Std.Security.Lock
import Tests.Unit

/-!
# Interfaces and methods from methods

A counter declared by an interface structure and implemented by a
structure of its methods' code; the counter with every method that writes
guarded by a check of its word arguments and given a deadline by
`Deadline.protect`, which knows nothing of it; a relay that calls the
counter through a handle on its interface; and a token with the lock
around its ERC-20 methods only.  Compiled code is run against the meaning,
call by call.

Known answers: the deadline and the cap are this file's; the encodings are
the ABI's; the error data are a selector and words, as `Failure.data`
builds them; `transferFrom(address,address,uint256)` and
`gasprice_bit_ether(int128)` share the selector `0x23b872dd`.  The
rejected declarations at the end are pinned with their messages.
-/

namespace Tests.Derive

open Omegyu Omegyu.Dsl Omegyu.Std Omegyu.Check

variable {V : Ty → Type}

/-! ## Actions infer symbolic arguments from the ABI types -/

example : ([U8, U16, U32, U64, U128, U160, U256, U512, U768, U1024] : List Ty) =
    [.u8, .u16, .u32, .u64, .u128, .u160, .u256, .u512, .u768, .u1024] := rfl

example : ([Address, I8, I32, I64, I128, I256, Bytes4, Bytes32, Bytes] : List Ty) =
    [.address, .i8, .i32, .i64, .i128, .i256, .bytes4, .bytes32, .bytes] := rfl

example : Action [List U128] (List U128) := fun amounts => pure amounts
example : Action [] Address := pure caller

-- Equal widths alone do not make two ABI types interchangeable.
example : True := by
  fail_if_success
    have : Action [Address] U160 := fun a => pure a
  fail_if_success
    have : Action [I128] U128 := fun n => pure n
  fail_if_success
    have : Action [Bytes32] U256 := fun b => pure b
  trivial

/-! ## A counter -/

/-- A counter. -/
structure ICounter where
  /-- The count. -/
  count : View U256
  /-- Adds to the count. -/
  add (amount : U256) : Call Unit
  /-- Sets the count. -/
  set (value : U256) : Call Unit
  deriving Interface

structure State where
  total : U256
  deriving Storable

def state : StoreOf State := Store.root _

/-- Choose the counter at installation. Only the amount is on the wire. -/
def add : ICounter.add.On State := fun s amount => do
  s.total += amount

def counter : ICounter.Impl where
  count := state.total.load
  add := add state
  set value := do state.total ≔ value

def plain : Contract := counter.module.deployed "Counter"

/-- The counter declares its interface, which it was built from. -/
example : plain.interfaces = [ICounter.interface] := rfl

/-! ## A check of any method's arguments -/

/-- The check's error, and the deadline's. -/
inductive Error where
  | TooLarge (word : U256)
  | deadline (e : Deadline.Error)
  deriving Errors

/-- Every word argument at most `cap`, whatever the method's parameters. -/
def capped (cap : Expr V .u256) : {τs : List Ty} → Args V τs → Code V Unit
  | [], () => pure ()
  | τ :: _, (x, xs) => do
    if same : τ = .u256 then
      let word : Expr V .u256 := same ▸ x
      require word ≤ cap else Error.revert (.TooLarge word)
    capped cap xs

/-- The counter, every method that writes checked and given a deadline. -/
def guarded : Contract :=
  (Deadline.protect (fun _ {_} xs => capped 1000 xs) counter.module).deployed "GuardedCounter"
    (declared := .of Empty Error)

/-- The signatures the guarded counter is called through: the view as it
was, the others with a deadline last; so it no longer claims `ICounter`. -/
example :
    guarded.methods.map Method.sig
      = [ ICounter.count.sig, { ICounter.add.sig with params := [.u256, .u256] },
          { ICounter.set.sig with params := [.u256, .u256] } ] ∧ guarded.interfaces = [] := by
  decide

/-! ## A contract that calls the counter through its interface -/

/-- A relay to a counter. -/
structure IRelay where
  /-- Adds to the counter. -/
  relay (amount : U256) : Call Unit
  deriving Interface

/-- The relay keeps the counter's address. -/
structure Relay.State where
  target : Address
  deriving Storable

def Relay.state : StoreOf Relay.State := Store.root _

/-- Adds to the counter at `target`, called through its interface. -/
def forward : IRelay.relay.Handler := fun amount => do
  let counter : ICounter.Handle _ := ⟨← Relay.state.target.load⟩
  counter.add amount

def relay : Contract :=
  let ctor : Action [Address] Unit := fun counter => do
    Relay.state.target ≔ counter
  IRelay.Impl.module { relay := forward } |>.deployed "Relay" ctor

/-! ## Calls through handles -/

/-- What the handles of `ICounter` and `IERC20` call: a statement for a
method without a result, the call named otherwise, and dropped by
`discard`.  -/
example (counter : ICounter.Handle V) (token : IERC20.Handle V) (x : Expr V .u256) :
    counter.add x = Sig.exec ICounter.add.sig counter.address x
      ∧ token.transfer counter.address x = Sig.invoke IERC20.transfer.sig token.address
          counter.address x
      ∧ discard (token.transfer counter.address x)
          = Code.discard (.call token.address IERC20.transfer.sig .none
              (counter.address, x, ())) :=
  ⟨rfl, rfl, rfl⟩

/-- Forwarding is per invocation and independent of the return type. -/
example (counter : ICounter.Handle V) (token : IERC20.Handle V) (x : Expr V .u256)
    (gas : CallGas) :
    counter.add x (gas := gas) =
      Code.discard (.call counter.address ICounter.add.sig .none (x, ()) gas)
    ∧ token.transfer counter.address x (gas := gas) =
      Code.stmt (.call token.address IERC20.transfer.sig .none (counter.address, x, ()) gas) :=
  ⟨rfl, rfl⟩

/-! ## The lock around the methods of ERC-20 only -/

def token : StoreOf ERC20.State := Store.root _

/-- The token's errors and the lock's. -/
inductive LockedError where
  | token (e : ERC20.Error)
  | lock (e : Lock.Error)
  deriving Errors

/-- A token whose `decimals` and owner's methods stay outside the lock. -/
def tokenOptions : ERC20.Options := { metadata := some ⟨"Test", "TST", 18⟩ }

def lockedToken : Contract :=
  ((ERC20.module token tokenOptions).aroundOn IERC20.interface Lock.all).deployed "LockedToken"
    (declared := .of ERC20.Event LockedError)

/-- The lock is around the methods ERC-20 names and no other. -/
example : ((ERC20.module token tokenOptions).aroundOn IERC20.interface Lock.all).methods
    = ((ERC20.module token tokenOptions).mapOn IERC20.interface (·.around Lock.all)).methods := rfl

/-! ## Runs -/

def alice : Address := 0xa11ce
def counterAt : Address := 0xc0
def relayAt : Address := 0x7e1a

def word (n : Nat) : U256 := BitVec.ofNat 256 n

/-- The data of a revert with an error and its argument words. -/
def reverted (e : ErrorDecl) (args : List U256) : Ended := .reverted (Failure.error e args).data

/-- What a method that returns a word returns. -/
def returned (n : Nat) : Ended := .returned (wordBytes [word n])

/-- What a method that returns nothing returns. -/
def done : Ended := .returned .empty

/-- The guarded counter's `add`, with its deadline. -/
abbrev addBy : Sig := { ICounter.add.sig with params := [.u256, .u256] }

def tests : List Test :=
  [ { name := "a deadline not passed lets the call through"
      check := do
        let net ← (Net.new { timestamp := 100 }).deploy guarded alice counterAt ()
        let (net, r) ← net.send alice counterAt addBy [word 5, word 200]
        expect "add" r done
        let (_, r) ← net.call alice counterAt ICounter.count.sig ()
        expect "count" r (returned 5) },
    { name := "the deadline itself is not passed"
      check := do
        let net ← (Net.new { timestamp := 100 }).deploy guarded alice counterAt ()
        let (_, r) ← net.send alice counterAt addBy [word 5, word 100]
        expect "add" r done },
    { name := "a passed deadline refuses the call with Expired"
      check := do
        let net ← (Net.new { timestamp := 100 }).deploy guarded alice counterAt ()
        let (net, r) ← net.send alice counterAt addBy [word 5, word 99]
        expect "add" r (reverted Deadline.Error.Expired.decl [])
        let (_, r) ← net.call alice counterAt ICounter.count.sig ()
        expect "count" r (returned 0) },
    { name := "the check sees the arguments"
      check := do
        let net ← (Net.new { timestamp := 100 }).deploy guarded alice counterAt ()
        let (net, r) ← net.send alice counterAt addBy [word 1001, word 200]
        expect "add" r (reverted Error.TooLarge.decl [word 1001])
        let set : Sig := { ICounter.set.sig with params := [.u256, .u256] }
        let (net, r) ← net.send alice counterAt set [word 1000, word 200]
        expect "set" r done
        let (_, r) ← net.call alice counterAt ICounter.count.sig ()
        expect "count" r (returned 1000) },
    { name := "the deadline is met before the check runs"
      check := do
        let net ← (Net.new { timestamp := 100 }).deploy guarded alice counterAt ()
        let (_, r) ← net.send alice counterAt addBy [word 1001, word 99]
        expect "add" r (reverted Deadline.Error.Expired.decl []) },
    { name := "the counter's method answers the relay's call through its signature"
      check := do
        let net ← Net.new.deploy plain alice counterAt ()
        let net ← net.deploy relay alice relayAt (counterAt, ())
        let (net, r) ← net.call alice relayAt IRelay.relay.sig (7, ())
        expect "relay" r done
        let (net, r) ← net.call alice relayAt IRelay.relay.sig (35, ())
        expect "relay" r done
        let (_, r) ← net.call alice counterAt ICounter.count.sig ()
        expect "count" r (returned 42) },
    { name := "the token with the lock around its ERC-20 methods runs as its meaning"
      check := do
        let net ← Net.new.deploy lockedToken alice counterAt ()
        let (net, r) ← net.call alice counterAt IERC20.transfer.sig (0xb0b, 0, ())
        expect "transfer" r (returned 1)
        let (_, r) ← net.call alice counterAt IERC20Metadata.decimals.sig ()
        expect "decimals" r (returned 18) },
    { name := "the ABI names the interface's parameters, the deadline's none"
      check := do
        let word := json% { name: "", type: "uint256" }
        let entries ← (Compile.abi guarded).getArr?
        let add := json% {
          type: "function", name: "add", inputs: [{ name: "amount", type: "uint256" }, $word],
          outputs: [], stateMutability: "nonpayable"
        }
        let count := json% {
          type: "function", name: "count", inputs: [], outputs: [$word], stateMutability: "view"
        }
        expect "add" (entries.filter (· == add)).size 1
        expect "count" (entries.filter (· == count)).size 1
        let transfer := json% {
          type: "function", name: "transferFrom",
          inputs: [{ name: "from", type: "address" }, { name: "to", type: "address" },
            { name: "value", type: "uint256" }],
          outputs: [{ name: "", type: "bool" }], stateMutability: "nonpayable"
        }
        let token ← (Compile.abi lockedToken).getArr?
        expect "transferFrom" (token.filter (· == transfer)).size 1 } ]

/-! ## Rejected declarations -/

structure Supply where
  supply : U256
  deriving Storable

def supply : Ref V (.value .u256) := (Store.root Supply : Store V Supply).supply

-- A method missing.
/-- error: Fields missing: `approve` -/
#guard_msgs in
example : IERC20.Impl where
  totalSupply := supply.load
  balanceOf _ := supply.load
  allowance _ _ := supply.load
  transfer _ _ := pure true
  transferFrom _ _ _ := pure true

-- A handler of another type than its method's.
/--
error: Type mismatch
  supply.load
has type
  Code ?m.19 (Expr ?m.19 Ty.u256)
but is expected to have type
  Code V✝ (Expr V✝ Ty.bool)
-/
#guard_msgs in
example : IERC20.Impl where
  totalSupply := supply.load
  balanceOf _ := supply.load
  allowance _ _ := supply.load
  transfer _ _ := supply.load
  approve _ _ := pure true
  transferFrom _ _ _ := pure true

-- A view that writes.
/--
error: could not synthesize default value for field 'decimals_reads' of
'Omegyu.Std.IERC20Metadata.Impl' using tactics
---
error: unsolved goals
case a
V : Ty → Type
⊢ (Stmt.store supply 0).ReadOnly
-/
#guard_msgs (whitespace := lax) in
example : IERC20Metadata.Impl where
  name := pure "Test"
  symbol := pure "TST"
  decimals := do supply ≔ 0; pure (.const 18)

/-- What no call can carry. -/
structure Opaque where
  count : Nat

-- A parameter of a type a call cannot carry.
/--
error: Interface: the parameter `o` of `Tests.Derive.IOpaque.take` is of `Opaque`, which has no
`Value` instance, so a call cannot carry it
-/
#guard_msgs (whitespace := lax) in
structure IOpaque where
  take (o : Opaque) : Call Unit
  deriving Interface

-- Two methods with one selector.
/--
error: Interface: `Tests.Derive.IClash.transferFrom` and `Tests.Derive.IClash.gasprice_bit_ether`
have one selector, 0x23b872dd, so a call cannot tell them apart
-/
#guard_msgs (whitespace := lax) in
structure IClash where
  transferFrom (src dst : Address) (amount : U256) : Call Bool
  gasprice_bit_ether (x : Val .i128) : Call Unit
  deriving Interface

-- A method of another interface called through a handle.
/--
error: Invalid field `decimals`: The environment does not contain
`Omegyu.Std.IERC20.Handle.decimals`, so it is not possible to project the field `decimals` from
an expression
  token
of type `IERC20.Handle V`
-/
#guard_msgs (whitespace := lax) in
example (token : IERC20.Handle V) : Code V Unit := discard <| token.decimals

/-- A `transfer` with another result. -/
structure IShadow where
  transfer (to : Address) (value : U256) : Call Unit
  deriving Interface

-- A module that answers `transfer` otherwise, put before the token: the
-- token's claim to `IERC20` no longer holds.
/--
error: could not synthesize default value for parameter 'conforms' using tactics
---
error: Tactic `decide` proved that the proposition
  IERC20.transfer.sig.AnsweredBy
    ({ transfer := fun {V} x x_1 => pure () }.module ++ ERC20.module fun {V} => token).methods
is false
-/
#guard_msgs in
example : Contract :=
  (IShadow.Impl.module { transfer _ _ := pure () } ++ ERC20.module token).deployed "Shadowed"

/-- A token's methods without `approve`, each built from its signature. -/
def partial_ : Module :=
  .ofMethods
    [ IERC20.totalSupply.sig.implement supply.load,
      IERC20.balanceOf.sig.implement fun _ => supply.load,
      IERC20.allowance.sig.implement fun _ _ => supply.load,
      IERC20.transfer.sig.implement fun _ _ => pure true,
      IERC20.transferFrom.sig.implement fun _ _ _ => pure true ]

-- A claim to an interface the methods do not implement, made by hand.
/--
error: could not synthesize default value for parameter 'conforms' using tactics
---
error: Tactic `decide` proved that the proposition
  IERC20.approve.sig.AnsweredBy
    (let __src := partial_;
      { methods := __src.methods, interfaces := [IERC20.interface] }).methods
is false
-/
#guard_msgs in
example : Contract := { partial_ with interfaces := [IERC20.interface] }.deployed "Partial"

/--
error: could not synthesize default value for parameter '_implemented' using tactics
---
error: Tactic `decide` proved that the proposition
  IERC20.approve.sig.AnsweredBy partial_.methods
is false
-/
#guard_msgs in
example : Module := partial_.aroundOn IERC20.interface Lock.all

/--
error: could not synthesize default value for parameter '_writes' using tactics
---
error: Tactic `decide` proved that the proposition
  (IERC20.totalSupply.sig.implement (fun {V} => supply.load) ⋯).mutability ≠ Mutability.view
is false
-/
#guard_msgs in
example : Method := (IERC20.totalSupply.sig.implement supply.load).makePayable

/--
error: could not synthesize default value for parameter 'quiet' using tactics
---
error: unsolved goals
case a
V : Ty → Type
a✝ : (IERC20.totalSupply.sig.implement (fun {V} => supply.load) ⋯).mutability = Mutability.view
xs✝ : Args Ty.denote (IERC20.totalSupply.sig.implement (fun {V} => supply.load) ⋯).params
x✝¹ : Ty
x✝ : Unit → Stmt Ty.denote x✝¹
follows✝ : ∀ (u : Unit), (x✝ u).ReadOnly
⊢ (Stmt.store supply 0).ReadOnly
-/
#guard_msgs in
example : Method :=
  (IERC20.totalSupply.sig.implement supply.load).guard fun _ => do supply ≔ 0

end Tests.Derive
