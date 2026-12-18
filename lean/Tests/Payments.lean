import Examples.Access.Delegation.Laws
import Examples.Assets.Escrow.Laws
import Omegyu.Compile.Resources.Certify
import Omegyu.Std.ERC.Token
import Tests.Gas.Calls

/-! # Token settlement at expiry and scoped revocation on the Prague VM -/

namespace Tests.Payments

open Omegyu Omegyu.Std Tests.Gas.Transaction

private def other : Address := 0xa11ce

private def request (target sender : Address) (sig : Sig) (args : Values sig.params) :
    Evm.Gas.Envelope :=
  let data := (Omegyu.Request.method sig (Values.encode sig.params args)).data
  { tx (some target) data with sender }

private def invoke (w : Evm.World) (dest fromAddr : Address) (sig : Sig) (args : Values sig.params)
    (atTime : U256) (expected : Option (List U256)) : Except String Evm.World := do
  let t := request dest fromAddr sig args
  let .ok r := Evm.Gas.transact Compile.Calls.prague.oracle t { timestamp := atTime } w
    | throw "invalid transaction"
  match r.answer.result.visible, expected with
  | .returned out, some words => expect sig.name out.data (wordBytes words).data
  | .reverted _, none => pure ()
  | _, _ => throw s!"unexpected result for {sig.name}"
  return r.settled

structure Costs where
  initBytes : Nat
  runtimeBytes : Nat
  creation : Nat
  first : Nat
  repeatGas : Nat
  deriving Repr

open Examples.Escrow Evm.Gas Tests.Machine in
private def checkReplies (image : Compile.Build contract .prague 4096 true)
    (e token : Address) (w : Evm.World) (deposit : Envelope) : Except String Unit := do
  let route := Resources.Route.method IEscrow.fund.sig
  let some row := image.entries.find? (·.route == route) | throw "missing fund estimate"
  let some p := row.byReply | throw "missing reply price"
  -- Prague reserves 2,600 gas for a possible cold delegation lookup.
  unless (p.eval 1).budget.gas == .plusCalls 29_068 do throw "unexpected one-word gas price"
  expect "one word memory" (p.eval 1).memory 4
  expect "stack peak" (p.eval 1).stack 12
  let check (n : Nat) (r : Receipt deposit) : Except String Unit := do
    unless (p.eval (words n)).budget.Holds 0 r.events do
      throw s!"reply schedule underpriced {n} bytes"
  check 32 (← image.bill deposit { timestamp := 2 } w).receipt
  for n in [0, 1, 31, 32, 33, 128, 129, 736, 4096, 65536] do
    let child := bytesOf [lit n, push0, .revert]
    let r := (← image.bill deposit { timestamp := 2 } (w.installCode token child)).receipt
    let .reverted data := r.answer.result.visible | throw "required a bubbled revert"
    expect "reply bytes" data.size n
    expect "balance rollback" (r.settled.account e).storage.size (w.account e).storage.size
    check n r
    if n > 128 then
      expect "peak in caller" (r.events.usage 0).memory (words n)
      if (p.eval (words n - 1)).budget.Holds 0 r.events then
        throw "one word short should miss the caller's copy"

open Examples.Escrow in
def escrowCosts : Except String Costs := do
  let token ← Token.contract.build
  let issue := { tx none (token.program.creation ++ wordBytes [1000]) with gas := 6_000_000 }
  let asset := (← token.bill issue {} (initial.credit other (10 ^ 18))).receipt
  expect "issue" asset.success true
  let image ← contract.build
  let _ ← image.certify
  let create := tx none (image.program.creation ++ wordBytes [asset.target.toWord, other.toWord, 5])
  let d := (← image.bill create {} asset.settled).receipt
  expect "created" d.success true
  let e := d.target
  let w ← invoke d.settled e sender IEscrow.fund.sig (1, ()) 1 none
  let w ← invoke w e other IEscrow.balance.sig () 1 (some [0])
  let w ← invoke w asset.target sender IERC20.approve.sig (e, 500, ()) 1 (some [1])
  let w ← invoke w e other IEscrow.fund.sig (100, ()) 1 none
  let deposit := request e sender IEscrow.fund.sig (100, ())
  checkReplies image e asset.target w deposit
  let first := (← image.bill deposit { timestamp := 2 } w).receipt
  let second := (← image.bill deposit { timestamp := 2 } first.settled).receipt
  expect "funds" (first.success && second.success) true
  expect "one balance slot" (second.settled.account e).storage.size 1
  let w ← invoke second.settled e other IEscrow.settle.sig () 3 none
  let w ← invoke w e sender IEscrow.balance.sig () 3 (some [200])
  let w ← invoke w e sender IEscrow.settle.sig () 3 (some [])
  let w ← invoke w asset.target sender IERC20.balanceOf.sig (other, ()) 3 (some [200])
  let w ← invoke w e sender IEscrow.settle.sig () 3 none
  let w ← invoke w e sender IEscrow.fund.sig (60, ()) 4 (some [])
  let w ← invoke w e sender IEscrow.fund.sig (1, ()) 5 none
  let w ← invoke w e other IEscrow.settle.sig () 5 (some [])
  let w ← invoke w e sender IEscrow.balance.sig () 5 (some [0])
  let w ← invoke w asset.target sender IERC20.balanceOf.sig (sender, ()) 5 (some [800])
  let _ ← invoke w asset.target sender IERC20.balanceOf.sig (e, ()) 5 (some [0])
  return ⟨image.program.creation.size, (d.settled.account d.target).code.size, d.gasUsed,
    first.gasUsed, second.gasUsed⟩

def escrow : Test := {
  name := "escrow: exact funding, release, refund at expiry and token rollback"
  check := discard escrowCosts }

open Examples.Delegation in
def delegationCosts : Except String Costs := do
  let image ← contract.build
  let _ ← image.certify
  let d := (← image.bill (tx none image.program.creation) {} (initial.credit other (10 ^ 18))).receipt
  expect "created" d.success true
  let r := d.target
  let op : Address := 0xb0b
  let grant := request r sender IDelegation.grant.sig (op, 42, 5, ())
  let first := (← image.bill grant {} d.settled).receipt
  let again := request r sender IDelegation.grant.sig (op, 42, 9, ())
  let second := (← image.bill again {} first.settled).receipt
  expect "grants" (first.success && second.success) true
  expect "one grant slot" (second.settled.account r).storage.size 1
  let allowed (w : Evm.World) (scope time bit : U256) :=
    invoke w r other IDelegation.allowed.sig (sender, op, scope, ()) time (some [bit])
  let w ← invoke second.settled r other IDelegation.grant.sig (op, 42, 0, ()) 1 (some [])
  let w ← allowed w 42 5 1
  let w ← allowed w 43 5 0
  let w ← allowed w 42 9 0
  let w ← invoke w r sender IDelegation.grant.sig (op, 42, 20, ()) 10 (some [])
  let w ← allowed w 42 11 1
  let w ← invoke w r sender IDelegation.grant.sig (op, 42, 0, ()) 11 (some [])
  let _ ← allowed w 42 11 0
  return ⟨image.program.creation.size, (d.settled.account d.target).code.size, d.gasUsed,
    first.gasUsed, second.gasUsed⟩

def delegation : Test := {
  name := "delegation: two principals, independent scopes, expiry and revocation"
  check := discard delegationCosts }

end Tests.Payments
