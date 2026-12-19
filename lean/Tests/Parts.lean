import Omegyu
import Omegyu.Check
import Omegyu.Logic.Parts
import Tests.Gas.Transaction
import Tests.Unit

/-!
# Contracts of several parts

Two modules that each read a value of their own deploy as one contract.
`++` puts a part, which is a module with its constructor, beside another.
The contract's constructor takes the arguments of both and installs one
value, which holds what each constructor returned. Each module reads its
own. A part that installs nothing adds nothing to the value.

Modules that share a value name the installed record themselves, and each
says where its own value is in it. The record holds a shared field once.

The laws of composition are in `Omegyu/Logic/Parts.lean`. The scenario at
the end deploys the compiled contracts and compares them with their source.
-/

namespace Tests.Parts

open Omegyu Omegyu.Dsl Omegyu.Check

structure Terms where
  token : Address
  seller : Address
  deriving Value

structure Fees where
  rate : U256
  collector : Address
  deriving Value

structure IEscrow where
  seller : View Address
  token : View Address
  deriving Interface

structure IFees where
  rate : View U256
  collector : View Address
  deriving Interface

structure ICounter where
  count : View U256
  bump : Call Unit
  deriving Interface

def Escrow.setup : Constructor [Address, Address] Terms := fun token seller =>
  return .mk token seller

def Escrow.impl : IEscrow.Impl.Given Terms where
  seller := return (← immutable).seller
  token := return (← immutable).token

/-- Whoever deploys the schedule collects the fees. -/
def Fees.setup : Constructor [U256] Fees := fun rate =>
  return .mk rate caller

def Fees.impl : IFees.Impl.Given Fees where
  rate := return (← immutable).rate
  collector := return (← immutable).collector

def count : Root (.value .u256) := { name := "Tests.Parts.count" }

def Counter.setup : Constructor [U256] Unit := fun start => do
  count.ref ≔ start

def Counter.impl : ICounter.Impl where
  count := count.ref.load
  bump := do count.ref += 1

def escrow : Part [Address, Address] Terms := Escrow.impl.module.behind Escrow.setup

def fees : Part [U256] Fees := Fees.impl.module.behind Fees.setup

def counter : Part [U256] Unit := Counter.impl.module.behind Counter.setup

/-! ## Side by side -/

def both : Contract := (escrow ++ fees).deployed "Both"

-- The constructor takes the arguments of both parts, in order.
example : both.ctorParams = [.address, .address, .u256] := rfl

-- One value holds what each constructor returned.
example : both.immutables.ty = .tuple [Ty.of Terms, Ty.of Fees] := rfl

example : both.methods.map (·.name) = ["seller", "token", "rate", "collector"] := rfl

/-- A part that installs nothing adds nothing to the value. -/
def counted : Contract := (counter ++ escrow).deployed "Counted"

example : counted.immutables.ty = Ty.of Terms := rfl

example : counted.ctorParams = [.u256, .address, .address] := rfl

def three : Contract := (escrow ++ counter ++ fees).deployed "Three"

example : three.immutables.ty = .tuple [Ty.of Terms, Ty.of Fees] := rfl

example : three.ctorParams = [.address, .address, .u256, .u256] := rfl

/-- One argument serves both parts: the token's issuer sells it. -/
def routed : Contract :=
  ((escrow ++ fees).on [Address, U256] fun token rate => (token, token, rate)).deployed "Routed"

example : routed.ctorParams = [.address, .u256] := rfl

/-! ## A value that two modules share

The contract names what it installs. Each module says where its own value
is in the record, so no field is stored twice. -/

structure Installed where
  token : Address
  seller : Address
  rate : U256
  deriving Value

def install : Constructor [Address, Address, U256] Installed := fun token seller rate =>
  return .mk token seller rate

/-- The seller collects the fees, and the record holds the seller once. -/
def shared : Contract :=
  (Escrow.impl.module.within Installed (fun held => .mk held.token held.seller) ++
    Fees.impl.module.within Installed (fun held => .mk held.rate held.seller))
    |>.deployed "Shared" install

example : shared.immutables.ty = Ty.of Installed := rfl

example : shared.immutables.ty.size = 3 := rfl

/-! ## Only parts marked `kept` move their configuration into storage -/

private def initialCount : Part [U256] Unit :=
  ((∅ : Module U256).behind (show Constructor [U256] U256 from fun n => pure n)).kept count.name

-- The counter claims no cell explicitly. Its constructor still writes the
-- reserved root, in either order, even after routing a shared argument.
/--
error: This code writes the storage root `Tests.Parts.count`, which another part of the
contract reserves. Only the operations of that part may read or write it. Use those operations,
or keep this data under another root.
-/
#guard_msgs (whitespace := lax) in
example : Contract := (initialCount ++ counter).proxied "Overwrite"

/--
error: This code writes the storage root `Tests.Parts.count`, which another part of the
contract reserves. Only the operations of that part may read or write it. Use those operations,
or keep this data under another root.
-/
#guard_msgs (whitespace := lax) in
example : Contract := ((counter ++ initialCount).on [U256] fun n => (n, n)).proxied "Overwrite"

-- Another part may read the configuration and use it to initialize a
-- different root. A transient root with the same name is independent.
private def copyCount : Constructor [] Unit := do
  let scratch : Root (.value .u256) := { name := count.name, region := .transient }
  scratch.ref ≔ (← count.ref.load)

example : Contract :=
  (initialCount ++ (∅ : Module .unit).behind copyCount).proxied "Copy"

example : Contract :=
  (escrow.kept "Tests.Parts.terms" ++ counter ++ fees.kept "Tests.Parts.fees").proxied "Three"

-- Every proxy shares the escrow's terms in the implementation bytecode.
-- Each proxy initializes its own fee schedule through the same code.
private def implementation : Contract :=
  (escrow ++ Std.Initializable.hosted (fees.kept "Tests.Parts.fees")).deployed
    "SharedTerms" (layout := .proxy)

/-! ## Each module reads its own value alone -/

-- Modules of different values do not append as they are.
/--
error: failed to synthesize instance of type class
  HAppend (Module Terms) (Module Fees)
-/
#guard_msgs (substring := true) in
example : Contract := (Escrow.impl.module ++ Fees.impl.module).deployed "Unplaced" install

-- A module is placed where a value of its own type is.
/--
error: Application type mismatch: The argument
  held.token
has type
  Expr V✝ Ty.address
but is expected to have type
  Expr V✝ Ty.u256
in the application
  Fees.Expr.mk held.token
-/
#guard_msgs in
example : Module Installed :=
  Fees.impl.module.within Installed (fun held => .mk held.token held.seller)

-- The constructor returns the record that the modules read.
/--
error: The constructor returns `Terms`, but this code reads `immutable` as `Installed`. Return what the code reads, or write the code for the type that the constructor returns.
-/
#guard_msgs in
example : Contract :=
  (Escrow.impl.module.within Installed (fun held => .mk held.token held.seller) ++
    Fees.impl.module.within Installed (fun held => .mk held.rate held.seller))
    |>.deployed "Short" Escrow.setup

/-! ## What the contract does -/

section Laws

variable (c : Context) (s : State)

/-- Each module reads its own part of the one installed value. -/
theorem reads :
    (both.handler IEscrow.token.sig).run c s = .ok ((c.immutable (Terms × Fees)).1.token, s) ∧
    (both.handler IFees.rate.sig).run c s = .ok ((c.immutable (Terms × Fees)).2.rate, s) :=
  ⟨rfl, rfl⟩

/-- The shared record gives each module its value: the collector is the
seller. -/
theorem shares :
    (shared.handler IEscrow.seller.sig).run c s = .ok ((c.immutable Installed).seller, s) ∧
    (shared.handler IFees.collector.sig).run c s = .ok ((c.immutable Installed).seller, s) :=
  ⟨rfl, rfl⟩

/-- The constructor of both parts runs the escrow's, then the schedule's,
and returns both values. This is `Part.setup_append` at these parts. -/
theorem constructs (token seller : Address) (rate : U256) :
    (Fn.apply ((escrow ++ fees).setup (κ := .unit)) (token, seller, rate, ())).indexed.run c s = (do
      let (terms, s₁) ← (Fn.apply (escrow.setup (κ := .unit)) (token, seller, ())).indexed.run c s
      let (schedule, s₂) ← (Fn.apply (fees.setup (κ := .unit)) (rate, ())).indexed.run c s₁
      pure ((terms, schedule, ()), s₂)) := by
  have joined : Fn.apply ((escrow ++ fees).setup (κ := .unit)) (token, seller, rate, ()) =
      Operand.Beside.join (Fn.apply escrow.setup (token, seller, ()))
        (Fn.apply fees.setup (rate, ())) :=
    Part.setup_append escrow fees (token, seller, ()) (rate, ())
  rw [joined]
  exact Part.run_join_pair _ _ c s

end Laws

/-! ## The compiled contracts -/

def alice : Address := 0xa11ce
def home : Address := 0xc0
def asset : Address := 0x70
def vendor : Address := 0x5e

open Gas.Transaction (initial tx)

private def initializeFees (rate : U256) : ByteArray :=
  (Request.method (Std.Initializable.sig [U256]) [rate]).data

private def deployProxy (world : Evm.World) (logic : Address) (proxy : Compile.Compiled)
    (rate : U256) : Except String (Address × Evm.World) := do
  let args := Values.encode Std.ERC1967Proxy.bootstrap.ctorParams
    (logic, (initializeFees rate).data.toList, ())
  let receipt ← Gas.Transaction.run world (tx none (proxy.creation ++ wordBytes args))
  unless receipt.success && (receipt.settled.account receipt.target).code == proxy.runtime do
    throw "proxy deployment failed"
  return (receipt.target, receipt.settled)

def proxies : Test :=
  { name := "Two ERC-1967 proxies share code immutables and keep separate fees"
    check := do
      let logic ← Compile.compile implementation
      let args := wordBytes [asset.toWord, vendor.toWord]
      let deploy := { tx none (logic.creation ++ args) with gas := 8_000_000 }
      let deployment ← Gas.Transaction.run initial deploy
      let target := deployment.target
      unless deployment.success && (deployment.settled.account target).code == logic.runtime ++ args do
        throw "the implementation did not install the escrow terms"
      let proxy ← Std.ERC1967Proxy.compile
      let (a, world) ← deployProxy deployment.settled target proxy 30
      let (b, world) ← deployProxy world target proxy 80
      let slot := BitVec.ofNat 256 (Layout.namespaceSlot "Tests.Parts.fees")
      expect "implementation storage" (world.sload target slot) 0
      for (address, rate) in [(a, 30), (b, 80)] do
        expect "proxy storage" (world.sload address slot) rate
        let repeatInit ← Gas.Transaction.run world (tx (some address) (initializeFees 999))
        let .reverted reason := repeatInit.answer.result.visible | throw "reinitialization accepted"
        let invalid := Std.Initializable.Error.InvalidInitialization.decl
        unless reason == (Failure.error invalid []).data do throw "unexpected initializer error"
        let getters := [(IEscrow.token.sig, asset.toWord), (IEscrow.seller.sig, vendor.toWord),
          (IFees.rate.sig, rate)]
        for (sig, expected) in getters do
          let call := tx (some address) (Request.method sig []).data
          let reply ← Gas.Transaction.run repeatInit.settled call
          let .returned data := reply.answer.result.visible | throw s!"{sig.name} failed"
          unless data == wordBytes [expected] do throw s!"unexpected {sig.name}" }

def composition : Test :=
  { name := "Parts side by side install one value, and each module reads its own"
    check := do
      for share in [false, true] do
        let net ← Net.new.deploy both alice home (asset, vendor, 30, ()) (share := share)
        expect "both values" (net.chain.accounts home).immutables
          [asset.toWord, vendor.toWord, 30, alice.toWord]
        let (net, seller) ← net.call alice home IEscrow.seller.sig ()
        expect "the escrow's seller" seller (.returned (wordBytes [vendor.toWord]))
        let (net, rate) ← net.call alice home IFees.rate.sig ()
        expect "the schedule's rate" rate (.returned (wordBytes [30]))
        let (_, collector) ← net.call alice home IFees.collector.sig ()
        expect "the schedule's collector" collector (.returned (wordBytes [alice.toWord]))
        let net ← Net.new.deploy three alice home (asset, vendor, 5, 30, ()) (share := share)
        expect "nothing from the counter" (net.chain.accounts home).immutables
          [asset.toWord, vendor.toWord, 30, alice.toWord]
        let (net, _) ← net.call alice home ICounter.bump.sig ()
        let (net, counted) ← net.call alice home ICounter.count.sig ()
        expect "the counter's start" counted (.returned (wordBytes [6]))
        let (_, rate) ← net.call alice home IFees.rate.sig ()
        expect "the rate beside the counter" rate (.returned (wordBytes [30]))
        let net ← Net.new.deploy routed alice home (asset, 30, ()) (share := share)
        let (_, seller) ← net.call alice home IEscrow.seller.sig ()
        expect "one argument for two" seller (.returned (wordBytes [asset.toWord]))
        let net ← Net.new.deploy shared alice home (asset, vendor, 30, ()) (share := share)
        expect "the seller once" (net.chain.accounts home).immutables
          [asset.toWord, vendor.toWord, 30]
        let (_, collector) ← net.call alice home IFees.collector.sig ()
        expect "the shared seller" collector (.returned (wordBytes [vendor.toWord])) }

end Tests.Parts
