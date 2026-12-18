import Examples.Crypto.DoubleHash
import Tests.Stateful
import Tests.Delegate
import Tests.RawCall

/-!
# Probes for native reads

Anvil runs the deployed probe against its native implementation. In
the three-way harness the destination runs a supplied test account,
so a missing result cannot be confused with a valid digest.
-/

namespace Tests.Precompile

open Omegyu Omegyu.Std Omegyu.Check Tests.Stateful

structure INative where
  hash (data : Bytes) : View Bytes32
  ripemd (data : Bytes) : View U160
  echo (data : Bytes) : View Bytes
  powMod (base exponent modulus : Bytes) : View Bytes
  recover (digest : Bytes32) (odd : Bool) (r s : U256) : View Address
  verify (digest : Bytes32) (r s x y : U256) : View Bool
  deriving Interface

def probe : INative.Impl where
  hash := Precompile.sha256
  ripemd := Precompile.ripemd160
  echo := Precompile.identity
  powMod := Precompile.modExp
  recover := Precompile.ecRecover
  verify := Precompile.p256Verify

def contract : Contract :=
  (probe.module.deployed "Native").restrict fun _ => .readOnly [1, 2, 3, 4, 5, 256]

private def fake (net : Net) (target : Address) (ok : Bool) : Net :=
  -- Echo or revert the input, including partial trailing words.
  let code : ByteArray := ⟨#[0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, if ok then 0xf3 else 0xfd]⟩
  let source := { net.chain.world with staticCall := fun _ to input _ =>
    if to = target then (ok, input) else (true, []) }
  { net with
    world := net.world.installCode target code
    addresses := target :: net.addresses
    chain := { net.chain with world := source } }

def responses : Test :=
  { name := "native reads check failure data, padding, size and empty-account success"
    check := do
      let net ← Net.new.deploy contract alice askerAt ()
      let data := [0x61, 0x62, 0x63]
      let read := fun (n : Net) => n.call alice askerAt INative.hash.sig (data, ())
      let empty := { net.chain.world with staticCall := fun _ _ _ _ => (true, []) }
      let (_, absent) ← read { net with chain := { net.chain with world := empty } }
      expect "missing digest" absent (.reverted (Precompile.malformedAt 2).data)
      let (_, short) ← read (fake net 2 true)
      expect "short digest" short (.reverted (Precompile.malformedAt 2).data)
      let (_, fail) ← read (fake net 2 false)
      expect "failed digest" fail (.reverted (Precompile.failed 2 data).data)
      let payload := List.replicate 32 0xff
      let (_, digest) ← (fake net 2 true).call alice askerAt INative.hash.sig (payload, ())
      expect "digest" digest (.returned ⟨payload.toArray⟩)
      let (_, dirty) ← (fake net 3 true).call alice askerAt INative.ripemd.sig (payload, ())
      expect "dirty high bits" dirty (.reverted (Precompile.malformedAt 3).data)
      for n in [0, 1, 31, 32, 33, 255] do
        let bytes := List.replicate n 0xab
        let (_, echoed) ← (fake net 4 true).call alice askerAt INative.echo.sig (bytes, ())
        expect "identity" echoed (.returned (wordBytes (Values.encode [.bytes] (bytes, ())))) }

/-- A pure host implementation at a code-free address. A synthetic
two-step vector makes either wrong input fail without an EVM stub. -/
def native : Test :=
  { name := "code-free native calls agree across source, IR and bytecode"
    check := do
      let net ← Net.new.deploy Examples.DoubleHash.contract alice askerAt ()
      let net ← net.deploy contract alice counterAt ()
      let tx : Evm.Transaction := {
        precompiles a :=
          if a = 4 then some (Evm.Native.checked fun _ => some)
          else if a = 2 then some (Evm.Native.checked fun _ data =>
            if data = [0xab] then some (Bytes.ofWord 9)
            else if data = Bytes.ofWord 9 then some (Bytes.ofWord 10)
            else none)
          else none }
      let hash := Examples.DoubleHash.IDoubleHash.hash256.sig
      let (_, out) ← net.call alice askerAt hash ([0xab], ()) 0 tx
      expect "chained native results" out (.returned (wordBytes [10]))
      let (_, fail) ← net.call alice askerAt hash ([0xac], ()) 0 tx
      expect "native failure" fail (.reverted (Precompile.failed 2 []).data)
      let host : Address := 0x2211
      let relay : Address := 0x2212
      let net ← net.deploy Tests.Delegate.contract alice host ()
      let net ← net.deploy Tests.RawCall.contract alice relay ()
      for (input, expected) in [([0xab], 1), ([0xac], 0)] do
        let (_, delegated) ← net.call alice host Tests.Delegate.IHost.run.sig (2, input, ()) 0 tx
        expect "delegated native" delegated (.returned (wordBytes [expected, 10, 20]))
        let (_, ordinary) ← net.call alice relay Tests.RawCall.IRelay.probe.sig (2, input, ()) 0 tx
        expect "ordinary native" ordinary (.returned (wordBytes [expected]))
      for n in [0, 1, 31, 32, 33, 65] do
        let bytes := List.replicate n 0xaa
        let (_, value) ← net.call alice counterAt INative.echo.sig (bytes, ()) 0 tx
        expect "native identity" value (.returned (wordBytes (Values.encode [.bytes] (bytes, ())))) }

end Tests.Precompile
