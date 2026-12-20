import Omegyu.Compile.Resources.MethodCost
import Tests.Gas.Bounds
import Tests.Gas.Loops

/-! # A compiled customer, Wrapped, and an input-dependent callee -/

namespace Tests.Gas.Network

open Omegyu Evm Evm.Gas Examples.Wrapped
open Tests.Gas.Bounds.Outgoing

private def account : Address := 42
private def customer : Address := 43

private def request (grant : Nat) (code data : ByteArray) (static : Bool)
    (address : Address := account) (owner : Address := account) : Gas.Request grant :=
  let world := Transaction.initial.installCode address code
  { original := world, world, depth := 2, block := {}, journal := { accounts := [address] }
    msg := {
      self := owner, codeAddress := some address, caller := customer,
      origin := Transaction.sender, code, data, static } }

private def links (net : Compile.Network .prague) {gas : Nat} (r : Gas.Request gas) : Bool :=
  match Gas.execute Compile.Calls.prague.oracle r with
  | .ok answer => (net.resolve r answer).isSome
  | .error _ => false

private def payload (sig : Sig) (words : List U256) : ByteArray := (Omegyu.Request.method sig words).data

private def funding : Except String Unit := do
  let wrapped ← Examples.Wrapped.certified
  let wallet := wrapped.endpoint ()
  let client ← c.certify
  let net := (Compile.Network.empty.install account wallet).install customer (client.endpoint ())
  let deposit := payload IWrapped.deposit.sig []
  let balance := payload IWrapped.balanceOf.sig [customer.toWord]
  unless wallet.contract.staticEntry balance && !wallet.contract.staticEntry deposit &&
      wallet.contract.staticEntry ⟨#[1, 2, 3]⟩ && !wallet.contract.staticEntry .empty do
    throw "static dispatch must distinguish a view, a write, a short selector and a receiver"
  let price := (wrapped.plan.ruleFor deposit).val.budget
  let .total gas := price.gas | throw "missing total"
  unless decide (wallet.Supports IWrapped.deposit.sig) &&
      !(decide (wallet.Supports { IWrapped.deposit.sig with result := .u256 })) do
    throw "typed support mismatch"
  unless links net (request gas wallet.code deposit false) &&
      links net (request gas wallet.code balance true) &&
      links net (request gas wallet.code balance false account customer) do
    throw "ordinary, static or delegated call not linked"
  for rejected in [links net (request (gas - 1) wallet.code deposit false),
      links net (request gas wallet.code deposit true),
      links net (request gas wallet.code deposit false customer),
      links net (request gas wallet.code deposit false 44),
      links net (request gas (wallet.code ++ ⟨#[0]⟩) deposit false)] do
    if rejected then throw "accepted the wrong code, grant, address or call mode"
  let data := payload ICalls.plain.sig [account.toWord]
  let world := (Transaction.initial.installCode account wallet.code).installCode
    customer client.build.program.runtime
  let receipt ← Transaction.run world (Transaction.tx (some customer) data)
  unless receipt.success && receipt.otherGas > 0 do throw "typed customer call did not execute"

/-- The installed helper requests 30,000 gas for a withdrawal. A
spending limit for the caller remains valid even if this child fails. -/
private def limited : Except String Unit := do
  let client ← c.certify
  let wallet ← Examples.Wrapped.certified
  let pay ← (wallet.endpoint ()).methodCost IWrapped.withdraw.sig
  let _ ← (client.endpoint ()).methodCost ICalls.run.sig (pay.atAddress account)
  return ()

/-- error: withdraw needs 80710 gas for its certificate. The caller requests 30000 with 0 guaranteed stipend. -/
#guard_msgs in
example := certify_links limited

private def composition : Except String Unit := do
  let client ← c.certify
  let wrapper ← Examples.Wrapped.certified
  let wallet := wrapper.endpoint ()
  let deposit ← wallet.methodCost IWrapped.deposit.sig
  let send ← wallet.methodCost IWrapped.withdraw.sig
  let customer := client.endpoint ()
  let plain ← customer.methodCost ICalls.plain.sig (deposit.atAddress account)
  let capped ← customer.methodCost ICalls.run.sig
  unless plain.price.bound.total == ⟨29_523, 9, 2⟩ do throw "wrong sum or peak"
  unless capped.price.children.gas == 50_000 && send.price.bound.total.gas == 80_710 do
    throw "lost a forwarded gas limit"
  if (customer.methodCost ICalls.plain.sig).isOk then throw "unbounded child"
  if (wallet.methodCost { IWrapped.deposit.sig with result := .u256 }).isOk then
    throw "wrong result type"
  let need : Compile.Demand := ⟨account, IWrapped.deposit.sig, 24_032⟩
  let offer : Compile.Demand.Offer := ⟨some account, some IWrapped.deposit.sig,
    .withStipend 24_032, 2300⟩
  unless need.accepts offer && !(need.accepts { offer with bonus := 0 }) &&
      !({ need with gas := 24_033 }.accepts offer) do throw "stipend accounting"

private def bounded : Except String Unit := do
  let release ← Loops.contract.certifyMethod Loops.ILoops.total.sig 3
  let method := release.endpoint ()
  let net := Compile.Network.empty.install account method
  unless links net (request 12000 method.code (Loops.input [3, 2, 1]) true) do
    throw "conditional method not linked"
  if links net (request 12000 method.code (Loops.input [4, 3, 2, 1]) true) then
    throw "accepted an out-of-domain call"

def tests : List Test :=
  [ ⟨"network: checked code, grants, selector, mode and deployment", funding⟩,
    ⟨"network: checked composition and grant limits", composition⟩,
    ⟨"network: conditional callee domain", bounded⟩ ]

end Tests.Gas.Network
