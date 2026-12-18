import Omegyu.Evm.Gas.Transaction.Law
import Omegyu.Evm.Resource.History
import Omegyu.Compile.Law.Sound.Deployment
import Omegyu.Lang.Call
import Examples.Storage.ExplicitLayout
import Examples.Assets.Wrapped
import Tests.Machine

/-!
# Receipts for Prague transactions

Deploy the explicit-layout example and run two calls using the
previous receipt's world. Small instruction sequences isolate access
pricing, refunds, failure and transaction boundaries.
-/

namespace Tests.Gas.Transaction

open Omegyu Omegyu.Evm Omegyu.Evm.Gas Tests.Machine

/-- The public test account for scalar one in the offline Geth comparison. -/
def sender : Address := 0x7e5f4552091a69125d5dfcb7b8c2659029395bdf

def initial : Evm.World := Evm.World.credit {} sender (10000 * 10 ^ 18)

def tx (to : Option Address) (data : ByteArray := .empty) : Envelope :=
  { sender, to, data, gas := 1000000, tx := { gasPrice := 2000000000 } }

def run (w : Evm.World) (t : Envelope) : Except String (Receipt t) := do
  let .ok r := transact simulate t {} w | throw "invalid transaction or missing native result"
  return r

structure Sample where
  name : String
  input : Envelope
  receipt : Receipt input
  code : ByteArray := .empty
  child : ByteArray := .empty
  balance : U256 := 0

def totals : Except String (List Sample) := do
  let build ← Compile.compile Examples.ExplicitLayout.contract
  let deploy := tx none build.creation
  let first ← run initial deploy
  unless first.success && (first.settled.account first.target).code == build.runtime do
    throw "deployment failed"
  let input := (Omegyu.Request.method Examples.ExplicitLayout.ITotals.add.sig [17]).data
  let add := tx (some first.target) input
  let second ← run first.settled add
  let third ← run second.settled add
  unless second.success && third.success do throw "add failed"
  return [⟨"deploy", deploy, first, .empty, .empty, 0⟩, ⟨"first", add, second, .empty, .empty, 0⟩,
    ⟨"repeat", add, third, .empty, .empty, 0⟩]

def target : Address := 0x1234

def sample (name : String) (ops : List Op) (access : AccessList := [])
    (data : ByteArray := .empty) (gas := 1000000) (child : List Op := [])
    (balance : U256 := 0) : Except String Sample := do
  let w := ((initial.installCode target (bytesOf ops)).credit target balance).installCode 42 (bytesOf child)
  let t := { tx (some target) data with gas, access }
  return ⟨name, t, ← run w t, bytesOf ops, bytesOf child, balance⟩

def cases : Except String (List Sample) := do
  let reads := [push0, Op.sload, push0, .sload, .stop]
  let write := [lit 1, push0, Op.sstore]
  let reset := [push0, push0, Op.sstore]
  let copied := [lit 1, lit 704, push0, Op.mcopy, .msize, .stop]
  let balance := [lit 42, Op.balance, lit 42, .balance, .origin, .balance,
                  .address, .balance, .coinbase, .balance, lit 10, .balance]
  return [
    ← sample "data" [.stop] [] ⟨#[0, 1, 0, 42]⟩,
    ← sample "cold" reads,
    ← sample "warm" reads [(target, [0])],
    ← sample "duplicates" reads [(target, [0,0]), (target, [0])],
    ← sample "other" reads [(42, [0])],
    ← sample "accounts" balance,
    ← sample "expansion" copied,
    ← sample "reset" (write ++ reset),
    ← sample "revert" (write ++ reset ++ [push0, push0, .revert]),
    ← sample "exception" [.invalid] [] .empty 35000,
    ← sample "out-of-gas" write [] .empty 43104,
    ← sample "exact" write [] .empty 43105 ]

def nested : Except String (List Sample) := do
  let sub := [push0, push0, push0, push0, lit 42, Op.gas]
  let send := [push0, push0, push0, push0, lit 1, lit 42, Op.gas]
  let changed := [lit 1, push0, Op.sstore]
  let read := sub ++ [.delegatecall, .pop, push0, .sload, .stop]
  let init := [lit 1, push0, push0, Op.create, .stop]
  let create2 := [push0, lit 1, push0, push0, Op.create2, .pop]
  return [
    ← sample "delegate" read (child := changed ++ [.stop]),
    ← sample "rollback" read (child := changed ++ [push0, push0, .revert]),
    ← sample "child-fault" (sub ++ [.staticcall, .stop]) (child := [.invalid]),
    ← sample "value" (send ++ [.call, .stop]) (child := [.stop]) (balance := 1),
    ← sample "new-account" (send ++ [.call, .stop]) (balance := 1),
    ← sample "callcode" (send ++ [.callcode, .stop]) (child := [.stop]) (balance := 1),
    ← sample "insufficient" (send ++ [.call, .stop]) (child := [.stop]),
    ← sample "create" init,
    ← sample "collision" (create2 ++ create2 ++ [.stop]),
    ← sample "destroy" [lit 42, .selfdestruct] (balance := 1) ]

/-- The relay forwards a deposit or withdrawal to Wrapped and propagates
failure. Empty input runs the receiver instead. Both jumps fit PUSH1. -/
private def relay (wrapped : Address) (receive : List Op) : ByteArray :=
  let send := [Op.jumpdest, .calldatasize, push0, push0, .calldatacopy,
    push0, push0, .calldatasize, push0, .callvalue, .pushWord wrapped.toWord, .gas, .call, .iszero]
  let start := 4 + (bytesOf receive).size
  bytesOf ([Op.calldatasize, lit start, .jumpi] ++ receive ++ send ++
    [lit (start + (bytesOf send).size + 4), .jumpi, .stop, .jumpdest,
      .returndatasize, push0, push0, .returndatacopy, .returndatasize, push0, .revert])

open Examples.Wrapped in
private def checkDeployment : Except String Unit := do
  let p ← Compile.compile contract
  let some a := Compile.Deployment.estimate p .interpreted 160 | throw "unknown constructor cost"
  let some body := a.totalGas | throw "constructor needs a child budget"
  let base := tx none p.creation
  let fee := Compile.Deployment.deposit contract p
  let gas := base.intrinsic .prague + body + fee
  expect "Wrapped constructor and deposit" (body, fee, gas) (145, 117800, 180621)
  let exactGas ← run initial { base with gas }
  unless exactGas.success && (exactGas.settled.account exactGas.target).code == p.runtime do
    throw "could not install the exact runtime at the certified limit"
  expect "gas left" exactGas.answer.left 0
  expect "deposit counted as a child" (Compile.Deployment.otherGas exactGas) 0
  let short ← run initial { base with gas := gas - 1 }
  match short.answer with
  | ⟨_, .failed .outOfGas, _⟩ => pure ()
  | _ => throw "an underfunded deposit must fail"
  expect "failed installation" (short.settled.account short.target).code.size 0
  let rejected ← run initial { base with gas, value := 1 }
  match rejected.answer.result with
  | .reverted data => expect "nonpayable revert" data.size 0
  | _ => throw "constructor did not reject the value"
  expect "reverted credit" (rejected.settled.account rejected.target).balance.toNat 0
  expect "no deposit on revert" rejected.otherGas 0
  let occupied := initial.installCode (base.target initial) p.runtime
  let collision ← run occupied { base with gas }
  match collision.answer with
  | ⟨_, .failed .collision, _⟩ => pure ()
  | _ => throw "constructor entered an occupied address"

open Examples.Wrapped in
private def checkWithdrawal : Except String Unit := do
  let build ← Compile.compile contract
  let deployed ← run initial (tx none build.creation)
  unless deployed.success do throw "Wrapped deployment failed"
  let w := deployed.target
  let heavy := relay w [lit 1, push0, .sstore, .stop]
  let light := relay w [.stop]
  let via (sig : Sig) (args : List U256) :=
    tx (some target) (Omegyu.Request.method sig args).data
  let funded ← run (deployed.settled.installCode target heavy)
    { via IWrapped.deposit.sig [] with value := 1000 }
  unless funded.success do throw "deposit failed"
  let withdraw := via IWrapped.withdraw.sig [500]
  let failed ← run funded.settled withdraw
  -- A cold zero-to-one write needs more than the entire grant.
  expect "receiver exhausted" failed.success false
  expect "receiver charge" (History.gross (failed.events.filter (·.atDepth 2))) 20_000
  expect "reverted payment" (failed.settled.account w).balance.toNat 1000
  let payload (r : Receipt withdraw .prague) := match r.answer.result with
    | .reverted bytes => some bytes
    | _ => none
  let localError := some (Omegyu.Failure.error Error.TransferFailed.decl []).data
  expect "receiver exhaustion reported locally" (payload failed) localError
  -- Expanding 2,048 words costs 14,336 gas. The recipient can afford it.
  let large := relay w [lit 65536, push0, .revert]
  let refused ← run (funded.settled.installCode target large) withdraw
  expect "large revert reported locally" (payload refused) localError
  expect "recipient memory" (refused.events.usage 2).memory 2048
  expect "payment frame memory" (decide ((refused.events.usage 1).memory ≤ 3)) true
  expect "unchanged balance" (refused.settled.account w).balance.toNat 1000
  let zero ← run funded.settled (via IWrapped.withdraw.sig [0])
  expect "no stipend" (History.gross (zero.events.filter (·.atDepth 2))) 17_700
  let retried ← run (failed.settled.installCode target light) withdraw
  expect "retry" retried.success true
  expect "payment" (retried.settled.account target).balance.toNat 500
  let rest ← run retried.settled withdraw
  expect "remaining credit" rest.success true
  expect "fully withdrawn" (rest.settled.account w).balance.toNat 0

private def bill (s : Sample) : Nat × Nat × Nat × Nat :=
  let r := s.receipt
  (r.gasUsed, r.refund, r.stack, r.memory)

def tests : List Test :=
  [ { name := "gas: Wrapped funded creation, collision and revert", check := checkDeployment }
  , { name := "gas: Wrapped withdrawal cap and rollback", check := checkWithdrawal }
  , { name := "gas: deploy ExplicitLayout, first and repeat add"
      check := do
        let samples ← totals
        expect "deployment and calls" (samples.map bill)
          [(121221,0,3,10), (43874,0,10,0), (26774,0,10,0)] }
  , { name := "gas: access list, reset, rollback and exact budget"
      check := do
        let samples ← cases
        expect "dynamic prices" (samples.map bill)
          [(21100,0,0,0), (23204,0,2,0), (25504,0,2,0), (31704,0,2,0),
           (27504,0,2,0), (24115,0,6,0), (21086,0,3,23), (34568,8641,2,0),
           (43213,0,2,0), (35000,0,0,0), (43104,0,2,0), (43105,0,2,0)]
        expect "status" (samples.map (·.receipt.success))
          [true,true,true,true,true,true,true,true,false,false,false,true] }
  , { name := "gas: nested transactions and Prague system instructions"
      check := do
        let inputs ← nested
        expect "bills" (inputs.map bill)
          [(45822,0,6,0), (47826,0,6,0), (984744,0,6,0), (30316,0,7,0),
           (55316,0,7,0), (30316,0,7,0), (30316,0,7,0), (53012,0,3,1),
           (985706,0,4,1), (53603,0,1,0)] }
  , { name := "gas: invalid envelopes and blob fee separation"
      check := do
        let t := tx (some target)
        let .error .intrinsic := transact simulate { t with gas := 20999 } {} initial
          | throw "intrinsic accepted"
        let .error .funds := transact simulate t {} {} | throw "unfunded transaction"
        let blob := { t with tx := { t.tx with blobHashes := [1 <<< 248] } }
        let .ok r := transact simulate blob { blobbasefee := 3 } initial | throw "blob rejected"
        expect "execution only" r.gasUsed 21000
        expect "blob and execution" r.fee (21000 * 2000000000 + 131072 * 3)
        expect "paid" (r.settled.account sender).balance.toNat (10000 * 10 ^ 18 - r.fee) } ]

end Tests.Gas.Transaction
