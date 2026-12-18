import Omegyu.Evm.Prague.Execution
import Tests.Machine

/-!
# Frame costs, rollback and boundary conditions
-/

namespace Tests.Gas.Frame

open Omegyu Evm Evm.Gas Tests.Machine

private def request (gas : Nat) (ops : List Op) (world : World := {}) : Request gas :=
  { original := world, world, depth := 0, block := {}, journal := { accounts := [21] }
    msg := { self := 21, code := bytesOf ops, origin := 23, caller := 23 } }

private def measure (gas : Nat) (ops : List Op) :
    Option (Nat × Nat × Nat × Nat × Nat) := do
  let .ok out := Gas.execute simulate (request gas ops) | none
  let .returned data .. := out.result | none
  let events := out.ledger.events
  return (out.left, events.gross, events.peak Event.height, events.peak Event.size,
    (U256.ofBytes data).toNat)

private def readGas : List Op := [.gas, push0, .mstore, lit 32, push0, .return]
private def lastByte : List Op := [lit 1, lit 704, .return]

example : measure 500 readGas = some (485, 15, 2, 1, 498) := by decide +kernel
example : measure 76 lastByte = some (0, 76, 2, 23, 0) := by decide +kernel
example : measure 75 lastByte = none := by decide +kernel

private def eval (gas : Nat) (ops : List Op) (callee : List Op := [])
    (oracle : Oracle := simulate) (balance : U256 := 0) : Except String (Answer gas 0) := do
  let w := (worldOf [(22, callee)]).credit 21 balance
  let .ok out := Gas.execute oracle (request gas ops w) | throw "missing answer"
  return out

private def call (value := 0) : List Op :=
  [push0, push0, push0, push0, lit value, lit 22, .gas, .call,
    push0, .mstore, lit 32, push0, .return]

private def reply (cost : Nat) : Oracle := fun {gas} r =>
  if cost ≤ gas then
    some ⟨gas - cost, .returned .empty r.world r.journal, Nat.sub_le _ _⟩
  else some ⟨0, .failed .native, Nat.zero_le _⟩

private def returned (out : Answer gas 0) : Except String U256 := do
  let .returned bytes .. := out.result | throw "expected success"
  return U256.ofBytes bytes

private def failed (out : Answer gas 0) (why : Failure) : Except String Unit := do
  let ⟨_, .failed reason, _⟩ := out | throw "expected an exception"
  unless why == reason do throw s!"unexpected {repr reason}"
  expect "unused" out.left 0
  expect "burn" out.ledger.events.gross gas

private def delegate : List Op :=
  [push0, push0, push0, push0, lit 22, .gas, .delegatecall, .pop, push0, .sload]

private def store : List Op := [lit 1, push0, .sstore]

def tests : List Test :=
  [ { name := "gas: exact terminal peak, GAS after charge, one gas short"
      check := do
        expect "gas" (measure 500 readGas) (some (485, 15, 2, 1, 498))
        expect "return" (measure 76 lastByte) (some (0, 76, 2, 23, 0))
        failed (← eval 75 lastByte) .outOfGas
        failed (← eval 100000 [lit 1, .push 32 (-1), .return]) .outOfGas }
  , { name := "gas: underflow, exact stack ceiling, overflow and infinite loop"
      check := do
        failed (← eval 300 [.pop]) (.instruction .stackUnderflow)
        let full := List.replicate 1024 push0
        let ok ← eval 2048 full
        expect "peak" (ok.ledger.events.peak Event.height) 1024
        expect "returned" (← returned ok) 0
        failed (← eval 5000 (push0 :: full)) (.instruction .stackOverflow)
        failed (← eval 1000 [.jumpdest, push0, .jump]) .outOfGas }
  , { name := "gas: EIP-150, refusal, revert, stipend and residual after a child fault"
      check := do
        let fault ← eval 100000 (call 0) [.invalid]
        expect "child failure" (← returned fault) 0
        expect "one sixty-fourth less resume" fault.left 1508
        let reverted ← eval 100000 (call 0) [push0, push0, .revert]
        expect "revert" (← returned reverted) 0
        expect "revert bill" reverted.ledger.events.gross 2632
        let zero ← eval 100000 (call 0) [.stop]
        expect "no value" zero.ledger.events.gross 2628
        let short ← eval 100000 (call 1) [.stop]
        expect "refusal" (← returned short) 0
        expect "stipend returned" short.ledger.events.gross 9329
        let paid ← eval 100000 (call 1) [.stop] simulate 5
        expect "funded" (← returned paid) 1
        expect "empty recipient execution" paid.ledger.events.gross 9329 }
  , { name := "gas: external replies replace exactly the child's bill"
      check := do
        for fee in [0, 1, 2300, 40000] do
          let out ← eval 100000 (call 0) [.invalid] (reply fee)
          let events := out.ledger.events
          expect "caller" events.known 2628
          expect "total" events.gross (2628 + fee)
          expect "boundary" (events.external.map External.used) [fee]
          expect "grant" (events.external.map External.grant) [95864]
        let missing := request 100000 [push0, push0, push0, push0, lit 2, .gas, .staticcall]
        let .error native := Gas.execute simulate missing | throw "guessed precompile result"
        expect "SHA256" native.target 2 }
  , { name := "gas: a reverting delegate loses its warmth but its target stays warm"
      check := do
        let reverted ← eval 100000 delegate (store ++ [push0, push0, .revert])
        expect "cold again" reverted.ledger.events.gross 26826
        let .returned _ back j := reverted.result | throw "caller failed"
        expect "lost write" (back.sload 21 0) 0
        expect "target" (j.accounts.contains 22) true
        let success ← eval 100000 delegate store
        expect "warm" success.ledger.events.gross 24822
        let .returned _ after _ := success.result | throw "write failed"
        expect "delegate storage" (after.sload 21 0) 1 }
  , { name := "gas: SELFDESTRUCT settlement, self-transfer and static refusal"
      check := do
        let self : Account := { balance := 9, nonce := 3, code := bytesOf [.stop] }
        let w : World := { accounts := ({} : Std.TreeMap Address Account).insert 21 self }
        let base := request 40000 [lit 21, .selfdestruct] w
        for fresh in [false, true] do
          let created : List Address := if fresh then [21] else []
          let j := { base.journal with created }
          for target in [21, 22] do
            let msg := { base.msg with code := bytesOf [lit target, .selfdestruct] }
            let r := { base with journal := j, msg }
            let .ok out := Gas.execute (g := 40000) simulate r | throw "no answer"
            let .returned _ after settled := out.result | throw "destruction failed"
            expect "owner" (after.account 21).balance (if target == 21 && !fresh then 9 else 0)
            expect "recipient" (after.account 22).balance (if target == 22 then 9 else 0)
            expect "deletions" settled.deletions created
            expect "nonce" (after.account 21).nonce 3
            expect "code before finalization" (after.account 21).code.size self.code.size
        let .ok no := Gas.execute (g := 40000) simulate
          { base with msg := { base.msg with static := true } } | throw "no static answer"
        failed no (.instruction .staticWrite) }
  , { name := "gas: SSTORE sentry and creation code deposit"
      check := do
        failed (← eval 2304 [push0, push0, .sstore]) .outOfGas
        let enough ← eval 2305 [push0, push0, .sstore]
        expect "no-op write" enough.left 101
        let r := request 276 lastByte
        let .ok ok := Gas.execute (g := 276) simulate { r with msg := { r.msg with codeAddress := none } }
          | throw "missing constructor"
        expect "exact deposit" (← returned ok) 0
        expect "balance" ok.left 0
        let s := request 275 lastByte
        let .ok no := Gas.execute (g := 275) simulate { s with msg := { s.msg with codeAddress := none } }
          | throw "missing constructor"
        failed no .outOfGas } ]

end Tests.Gas.Frame
