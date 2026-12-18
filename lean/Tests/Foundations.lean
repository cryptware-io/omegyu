import Omegyu
import Tests.Unit

/-!
# Hashing and instructions
-/

namespace Tests.Foundations

open Omegyu Omegyu.Evm

def keccak (input expected : String) : Test :=
  { name := s!"keccak256 of {input.length} bytes"
    check := expect "hash" (Hex.encode (Keccak.hash input.toUTF8)) expected }

/-- Every byte decodes to the instruction with that byte, or to `invalid`. -/
def opcodes : Test :=
  { name := "an instruction's byte decodes to the instruction"
    check := do
      let mut valid := 0
      for b in [0:256] do
        let decoded := Op.decode (ByteArray.mk #[UInt8.ofNat b]) 0
        if decoded.opcode.toNat = b then valid := valid + 1
        else if decoded.opcode != 0xfe then
          throw s!"byte {b} decodes to an instruction with byte {decoded.opcode}"
      expect "instructions" valid 149 }

/-- A push is as long as its value needs and decodes to itself. -/
def pushes : Test :=
  { name := "the shortest push of a word decodes to it"
    check := do
      for value in [0, 1, 255, 256, 65535, 65536, 2 ^ 160 - 1, 2 ^ 255, 2 ^ 256 - 1] do
        let word := BitVec.ofNat 256 value
        let code := (Op.pushWord word).encode
        let bytes := if value = 0 then 0 else (Nat.log2 value) / 8 + 1
        expect s!"length of the push of {value}" code.size (1 + bytes)
        match Op.decode code 0 with
        | .push _ decoded => expect s!"push of {value}" decoded.toNat value
        | _ => throw s!"the push of {value} does not decode to a push" }

def tests : List Test :=
  [ keccak "" "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470",
    keccak "abc" "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45",
    keccak "transfer(address,uint256)"
      "a9059cbb2ab09eb219583f4a59a5d0623ade346d962bcd4e46b11da047c9049b",
    -- Three blocks of the sponge.
    keccak (String.ofList (List.replicate 300 'a'))
      "5b7e0e47a96f32a88b4f14ca177982790807c40e1a105742ba0fc1babe1ef826",
    opcodes, pushes ]

end Tests.Foundations
