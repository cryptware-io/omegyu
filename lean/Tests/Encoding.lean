import Omegyu.Dsl.Arguments
import Omegyu.Check
import Omegyu.Dsl.Deriving.Interface
import Omegyu.Logic.AbiEncode
import Tests.Unit

/-! # ABI buffers survive further allocations and compose with selectors -/

namespace Tests.Encoding

open Omegyu Omegyu.Check Omegyu.Dsl

structure IEncoder where
  nested (owner : Address) (messages : List Bytes) (blob : Bytes) : View Bytes
  fixedPair (owner : Address) (n : U128) : View Bytes
  noData : View Bytes
  deriving Interface

def impl : IEncoder.Impl where
  nested owner messages blob := do
    let encoded ← ABI.calldata IEncoder.nested.sig (owner, messages, blob)
    return encoded ++ blob
  fixedPair owner n := pure (ABI.encode (owner, n))
  noData := pure (ABI.encode ())

def contract := impl.module.deployed "Encoder"

def scenario : Test :=
  { name := "typed ABI bytes, selector, nested tails and empty encoding"
    check := do
      let net ← Net.new.deploy contract 10 11 ()
      let check (sig : Sig) (args : Values sig.params) (expected : Bytes) := do
        let (_, got) ← net.call 10 11 sig args
        expect sig.name got (.returned (wordBytes (Values.encode [.bytes] (expected, ()))))
      check IEncoder.noData.sig () []
      check IEncoder.fixedPair.sig (12, 34, ()) (wordBytes [12, 34]).data.toList
      let sig := IEncoder.nested.sig
      for n in [0, 1, 31, 32, 33, 65] do
        let blob := List.replicate n (0xff : UInt8)
        let args : Values sig.params := (12, [[], blob, [1, 2, 3]], blob, ())
        check sig args ((Request.method sig (Values.encode sig.params args)).data.data.toList ++ blob) }

end Tests.Encoding
