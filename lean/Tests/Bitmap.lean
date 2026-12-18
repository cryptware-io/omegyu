import Omegyu.Std.Data.Bitmap.Law
import Omegyu.Check
import Omegyu.Compile.Abi
import Tests.Unit

/-!
# Indexed packed flags in a local word and two storage regions
-/

namespace Tests.Bitmap

open Omegyu Omegyu.Std Omegyu.Dsl Omegyu.Check

def saved : StoreOf Std.Bitmap := Store.named "example.flags"
def temporary : StoreOf Std.Bitmap := Store.named "example.flags" .transient

def contract : Contract :=
  (Module.ofMethods [
    .procedure "mark" [U256] fun i => saved.set i,
    .procedure "reset" [U256] fun i => saved.clear i,
    .view "marked" [U256] .bool fun i => saved.get i,
    .procedure "touch" [U256] fun i => temporary.set i,
    .view "touched" [U256] .bool fun i => temporary.get i,
    .view "localWord" [U256, U256] .u256 fun w i => val (Std.Bitmap.put w i true),
    .view "localBit" [U256, U256] .bool fun w i => val (Std.Bitmap.test w i)
  ]).deployed "Bitmap"

def scenario : Test :=
  { name := "bitmap: raw buckets, region isolation, maximum index and a local word"
    check := do
      let d ← deploy contract 1 100
      let top : U256 := ~~~0
      let hi := (1 : U256) <<< 255
      let mut d := d
      for i in [0, 1, 255, 256, top] do
        let (next, result) ← call d 1 (calldata "mark" [.u256] [i])
        expect "set" result (.returned default)
        d := next
      let base := BitVec.ofNat 256 (Layout.namespaceSlot "example.flags")
      let slot (key : U256) := U256.ofBytes (Keccak.hash (wordBytes [key, base]))
      expect "three flags in one slot" (d.world.sload d.address (slot 0)) (hi + 3)
      expect "next slot" (d.world.sload d.address (slot 1)) 1
      expect "last possible slot" (d.world.sload d.address (slot (top >>> 8))) hi
      let (touched, _) ← call d 1 (calldata "touch" [.u256] [1])
      let (cleared, _) ← call touched 1 (calldata "reset" [.u256] [1])
      for (name, i, bit) in [("marked", 1, 0), ("marked", 0, 1), ("marked", 255, 1),
          ("marked", 256, 1), ("marked", top, 1), ("touched", 1, 1), ("touched", 0, 0)] do
        let (_, result) ← call cleared 1 (calldata name [.u256] [i])
        expect name result (.returned (wordBytes [bit]))
      for (name, i, result) in [("localWord", 7, hi + 128), ("localBit", 255, 1),
          ("localBit", 254, 0)] do
        let (_, actual) ← call d 1 (calldata name [.u256, .u256] [hi, i])
        expect name actual (.returned (wordBytes [result])) }

end Tests.Bitmap
