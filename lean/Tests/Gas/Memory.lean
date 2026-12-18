import Omegyu.Evm.Gas.Memory.Law
import Tests.Machine

/-!
# Memory expansion on Prague bytecode

The first quadratic increment is at 23 words. Exercise both directions
of MCOPY and a call with a larger reply buffer than its input.
-/

namespace Tests.Gas.Memory

open Omegyu Omegyu.Evm Tests.Machine
open Omegyu.Evm.Gas.Memory

example : (quote 0 [(0, 22 * 32)]).gas = 66 := by decide
example : (quote (22 * 32) [(22 * 32, 1)]).gas = 4 := by decide
example : (quote 32 [(2 ^ 256 - 1, 0)]).gas = 0 := by decide
example : (quote 0 [(2 ^ 256 - 1, 2)]).size = 2 ^ 251 + 1 := by decide

private def input (op : Op) (stack : List U256) : Frame :=
  { Frame.enter {} { self := 11, code := op.encode, caller := 12, origin := 12 } {}
    with stack }

example : (quote 0 (input .staticcall [4100, 13, 32, 32, 704, 1]).requests).gas = 70 := by
  decide +kernel

private def checkCopy (src dst n bytes gas : Nat) : Except String Unit := do
  let f := input .mcopy [BitVec.ofNat 256 dst, BitVec.ofNat 256 src, BitVec.ofNat 256 n]
  expect "copy expansion" (quote 0 f.requests).gas gas
  let .next g := step f | throw "expected MCOPY to continue"
  expect "bytes" g.memory.bytes.size bytes
  let next := { g with msg := { g.msg with code := Op.msize.encode }, pc := 0 }
  let .next m := step next | throw "expected MSIZE to continue"
  expect "MSIZE" (m.stack.headD 0).toNat bytes
  expect "repeated expansion" (quote g.memory.bytes.size f.requests).gas 0

def tests : List Test :=
  [ { name := "gas: MCOPY expands once for both intervals, including a distant source"
      check := do
        checkCopy 704 0 1 736 70
        checkCopy 0 704 1 736 70
        checkCopy 63 0 2 96 9
        checkCopy 999 888 0 0 0 }
  , { name := "gas: output buffer expands even for an empty reply"
      check := do
        let f := input .staticcall [4100, 13, 32, 32, 704, 1]
        expect "call expansion" (quote 0 f.requests).gas 70
        let .call sub := step f | throw "expected a child call"
        let g := sub.resume (.returned .empty) {}
        expect "after reply" g.memory.bytes.size 736 }
  , { name := "gas: adjacent, overlapping and repeated ranges"
      check := do
        for k in [0:48] do
          let ranges := [(0, 32 * k), (32 * k, 1), (0, 32 * k + 1)]
          let q := quote 0 ranges
          expect "allocation" q.size (k + 1)
          expect "linear and quadratic" q.gas (3 * (k + 1) + (k + 1) ^ 2 / 512)
          expect "permutation" (quote 0 ranges.reverse).gas q.gas
          expect "already covered" (quote (32 * q.size) ranges).gas 0 } ]

end Tests.Gas.Memory
