import Omegyu.Evm.Prague.Law
import Tests.Machine

/-!
# Prague instruction costs

The universal byte table check lives in Prague.Format.Law.
These tests exercise the schedule on concrete states.
-/

namespace Tests.Gas.Schedule

open Omegyu Omegyu.Evm Omegyu.Evm.Gas

private def input (op : Op) (args : List U256) (world : World := {}) : Frame :=
  { Frame.enter {} { self := 11, code := op.encode, caller := 12, origin := 12 } world
    with stack := args }

private def cost (op : Op) (args : List U256) (gas : Nat) (j : Journal := {})
    (w : World := {}) (original : World := {}) (refund : Int := 0) : Except String Unit := do
  let f := input op args w
  if ok : Ready f then
    let q := Gas.quote original j f ok
    expect s!"price {repr op}" q.upfront gas
    expect "refund" (q.terms.journal.refund - j.refund) refund
  else throw "unexpected underflow"

private def warm : Journal := { accounts := [14], slots := [(11, 1)] }

private def callcode : Except String Unit := do
  let w := (Machine.worldOf [(14, [.stop])]).credit 11 5
  let f := input .callcode [2100, 14, 5, 0, 0, 704, 1] w
  let .call sub := step f | throw "CALLCODE refused"
  expect "self" sub.msg.self 11
  expect "caller" sub.msg.caller 11
  expect "target" sub.msg.codeAddress (some 14)
  expect "value" sub.msg.value 5
  expect "balance" (sub.world.account 11).balance 5
  expect "expansion" (sub.resume (.reverted .empty) {}).memory.bytes.size 736

def tests : List Test :=
  [ { name := "gas: exponent length in bytes"
      check := do
        cost .exp [257, 0] 10
        cost .exp [1, 255] 60
        cost .exp [2, 256] 110
        cost .exp [3, -1] 1610 }
  , { name := "gas: copy, log and hash include memory"
      check := do
        for op in [Op.codecopy, .calldatacopy, .returndatacopy, .mcopy] do
          let f := { input op [0, 0, 33] with returndata := ⟨Array.replicate 33 0⟩ }
          if h : Ready f then expect "33 bytes" (Gas.quote {} {} f h).upfront 15
          else throw "copy refused"
        cost .extcodecopy [14, 0, 0, 33] 2612
        cost .extcodecopy [14, 0, 0, 33] 112 warm
        cost .keccak256 [0, 33] 48
        cost (.log 2) [0, 33, 1, 2] 1395 }
  , { name := "gas: access temperatures, sentry, dirty and clean writes"
      check := do
        let full := World.sstore {} 11 1 3
        cost .sload [1] 2100
        cost .sload [1] 100 warm
        cost .sstore [1, 0] 2200
        cost .sstore [1, 3] 22100
        cost .sstore [1, 0] 5000 {} full full 4800
        cost .sstore [1, 0] 100 warm full {} 19900
        cost .sstore [1, 3] 100 warm {} full (-2000)
        cost .sstore [1, 4] 100 warm {} full (-4800)
        cost .sstore [1, 3] 100 warm (World.sstore {} 11 1 4) full 2800
        let f := input .sstore [1, 0]
        if h : Ready f then expect "sentry" (Gas.quote {} warm f h).required 2301
        else throw "SSTORE refused" }
  , { name := "gas: CALLCODE keeps self, observes the specified value and reserves reply space"
      check := callcode }
  , { name := "gas: message calls, destruction, creation and account liveness"
      check := do
        let w := World.credit {} 11 2
        cost .call [1000, 14, 1, 0, 0, 0, 0] 36600 {} w
        cost .call [1000, 14, 1, 0, 0, 0, 0] 9100 warm (w.credit 14 1)
        cost .callcode [1000, 14, 1, 0, 0, 0, 0] 11600 {} w
        cost .delegatecall [1000, 14, 0, 0, 0, 0] 100 warm
        cost .staticcall [1000, 14, 0, 0, 704, 1] 2670
        cost .selfdestruct [14] 32600 {} w
        cost .selfdestruct [14] 5000 warm
        cost .create [0, 0, 33] 32010
        cost .create2 [0, 0, 33, 5] 32022
        let .next empty := step (input .extcodehash [14] (w.credit 14 0)) | throw "empty"
        let .next live := step (input .extcodehash [14] (w.credit 14 1)) | throw "live"
        expect "dead" empty.stack [0]
        expect "live" live.stack [U256.ofBytes (Keccak.hash .empty)] } ]

end Tests.Gas.Schedule
