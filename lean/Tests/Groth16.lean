import Omegyu.Std.Crypto.Groth16.Law
import Tests.Gas.Transaction

/-!
# A Groth16 proof from snarkjs 0.7.5

Source is arkworks-rs/circom-compat at 09e92d4c5887cec9ea558dc7e775a8ab3b02aafc,
`test-vectors/test.zkey` and `mycircuit-witness.json`. The public product
is 33. The witness factors are 3 and 11. Only use this key in tests.
-/

namespace Tests.Groth16

open Omegyu Omegyu.Dsl Omegyu.Std.Groth16 Omegyu.Evm Omegyu.Evm.Gas
open Tests.Gas.Transaction

private def key : Key .bn254 1 where
  alpha :=
    ⟨20491192805390485299153009773594534940189261866228447918068658471970481763042,
     9383485363053290200918347156157836566562967994039712273449902621266178545958⟩
  beta :=
    ⟨⟨6375614351688725206403948262868962793625744043794305715222011528459656738731,
      4252822878758300859123897981450591353533073413197771768651442665752259397132⟩,
     ⟨10505242626370262277552901082094356697409835680220590971873171140371331206856,
      21847035105528745403288232691147584728191162732299865338377159692350059136679⟩⟩
  gamma :=
    ⟨⟨10857046999023057135944570762232829481370756359578518086990519993285655852781,
      11559732032986387107991004021392285783925812861821192530917403151452391805634⟩,
     ⟨8495653923123431417604973247489272438418190587263600148770280649306958101930,
      4082367875863433681332203403145435568316851327593401208105741076214120093531⟩⟩
  delta :=
    ⟨⟨10857046999023057135944570762232829481370756359578518086990519993285655852781,
      11559732032986387107991004021392285783925812861821192530917403151452391805634⟩,
     ⟨8495653923123431417604973247489272438418190587263600148770280649306958101930,
      4082367875863433681332203403145435568316851327593401208105741076214120093531⟩⟩
  offset :=
    ⟨6819801395408938350212900248749732364821477541620635511814266536599629892365,
     9092252330033992554755034971584864587974280972948086568597554018278609861372⟩
  coefficients := #v[
    ⟨17882351432929302592725330552407222299541667716607588771282887857165175611387,
     18907419617206324833977586007131055763810739835484972981819026406579664278293⟩]

private def proof : Proof .bn254 where
  a :=
    ⟨9762005210341304650632091247089804123979613948130971188378742435816585437673,
     17690757360227099845772274774001250132754679874462422984213886707341715489267⟩
  b :=
    ⟨⟨6290871955870859372241851661180146009990576367854399711967766402475520444145,
      4616964108756342473266607697956187838500351613588356288065942096074903474690⟩,
     ⟨11103511294181474672976202736861863169774135134324148503207597996206229703608,
      9099279735683775942546334308968599363680624396113746747552413460787808492569⟩⟩
  c :=
    ⟨9529119723682414100668269007611635646883402966849947888171189353300908928326,
     11590823073680724163696140738799473460244553046445122309369323263147501371913⟩

structure IVerifier where
  verifyProof (proof : Proof .bn254) (signals : Vector U256 1) : View Bool
  deriving Interface

def impl : IVerifier.Impl where
  verifyProof := fixed .bn254 key

def contract : Contract := impl.module.deployed "Verifier"

private def withKey : IVerifier.Impl.Given (Key .bn254 1) where
  verifyProof p xs := do
    let k ← immutable
    verifier .bn254 k p xs

private def setup : Constructor [Key .bn254 1] (Key .bn254 1) := fun k => pure k

private def suppliedKey : Contract := withKey.module.deployed "Verifier" setup

private def request (to : Address) (p : Proof .bn254) (signal : U256) :=
  let sig := IVerifier.verifyProof.sig
  let data := Values.encode sig.params (toVal p, toVal #v[signal], ())
  tx (some to) (Omegyu.Request.method sig data).data

private def checkVerifier (oracle : Oracle .prague) (c : Contract) (args : Values c.ctorParams) :
    Except String Unit := do
  let program ← Compile.compile c
  let data := program.creation ++ wordBytes (Values.encode c.ctorParams args)
  let deployment ← Tests.Gas.Transaction.run initial { tx none data with gas := 8000000 }
  unless deployment.success do throw "deployment failed"
  let mut w := deployment.settled
  for (point, signal, expected) in [
      (proof, 33, some true), (proof, 33, some true), (proof, 34, some false),
      (proof, Curve.bn254.order + 33, none), (proof, Curve.bn254.order, none),
      ({ proof with a.y := Std.Groth16.BN254.modulus }, 33, none),
      ({ proof with a.x := Std.Groth16.BN254.modulus }, 33, none),
      ({ proof with b.y.real := 0 }, 33, none),
      ({ proof with c := key.alpha }, 33, some false)] do
    let t := request deployment.target point signal
    let .ok r := transact oracle t {} w
      | throw "invalid transaction or missing precompile"
    w := r.settled
    match r.answer.result.visible, expected with
    | .returned data, some good =>
      unless data == wordBytes [if good then 1 else 0] do throw "wrong pairing result"
    | .reverted _, none => pure ()
    | _, _ => throw s!"unexpected result for {signal.toNat}"

def scenario (oracle : Oracle .prague) : Test := {
  name := "Groth16 BN254 with an embedded or immutable verification key"
  check := do
    checkVerifier oracle contract ()
    checkVerifier oracle suppliedKey (toVal key, ()) }

end Tests.Groth16
