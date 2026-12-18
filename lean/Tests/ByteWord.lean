import Tests.Stateful

/-! # Network order, short circuiting and the last partial word -/

namespace Tests.ByteWord

open Omegyu Omegyu.Dsl Omegyu.Check Tests.Stateful

structure IWire where
  encode (tag : U8) (n : U32) (v : U128) (word : Bytes32) : View Bytes
  readAt (input : Bytes) (i : U256) : View Bytes32
  safe (input : Bytes) (skip : Bool) : View Bool
  deriving Interface

def wire : IWire.Impl where
  encode tag n v word := do
    return (tag.packBE ++ n.packBE) ++ (v.packBE ++ word.asWord.packBE)
  readAt input i := do
    return (input.chunk i).asBytes32
  safe input skip := do
    return skip || input.chunk 0 == 0

def contract := wire.module.deployed "Wire"

def words : Test :=
  { name := "packed integers preserve leading zeros and partial reads stop at the last word"
    check := do
      let net ← Net.new.deploy contract alice askerAt ()
      let word := BitVec.ofNat 256 (2 ^ 255 + 0xab)
      let payload : List UInt8 := [0xfe, 0, 1, 2, 3] ++ List.replicate 15 0 ++ [0xff] ++
        [0x80] ++ List.replicate 30 0 ++ [0xab]
      let (_, out) ← net.call alice askerAt IWire.encode.sig (0xfe, 0x010203, 0xff, word, ())
      expect "widths" out (.returned (wordBytes (Values.encode [.bytes] (payload, ()))))
      let panic := Ended.reverted (Failure.panic 0x32).data
      for n in [0, 1, 31, 32, 33, 63, 64, 65] do
        let data := List.replicate n (0xff : UInt8)
        for i in [0, 1, 2, 3, 2 ^ 256 - 1] do
          let (_, got) ← net.call alice askerAt IWire.readAt.sig (data, BitVec.ofNat 256 i, ())
          let expected := if 32 * i < n then
            Ended.returned ⟨((data.drop (32 * i) ++ List.replicate 31 0).take 32).toArray⟩
            else panic
          expect s!"read {i} of {n} bytes" got expected
      let (_, skipped) ← net.call alice askerAt IWire.safe.sig ([], true, ())
      expect "skipped read" skipped (.returned (wordBytes [1]))
      let (_, forced) ← net.call alice askerAt IWire.safe.sig ([], false, ())
      expect "forced read" forced panic }

end Tests.ByteWord
