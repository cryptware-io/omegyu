import Examples.Crypto.Verifier.Vectors
import Tests.Gas.Transaction

/-!
# Deploy and run a BLS12-381 verifier on the Prague machine

The test uses the points in the published snarkjs vectors. It never reads
the reference products used by the conditional Lean proofs. The certificate
passed at 229,710 gas. Reducing the ceiling by one failed elaboration.
-/

namespace Tests.Verifier

open Omegyu Omegyu.Evm Omegyu.Evm.Gas Omegyu.Std.Groth16
open Examples.Verifier Examples.Verifier.Vectors Tests.Gas.Transaction

private def execute (oracle : Oracle .prague) (w : Evm.World) (t : Envelope) :
    Except String (Receipt t) := do
  let .ok receipt := transact oracle t {} w
    | throw "invalid transaction or unavailable curve operation"
  return receipt

private def request (to : Address) (p : Proof .bls12381) (inputs : Vector U256 2) : Envelope :=
  let sig := IVerifier.verifyProof.sig
  let data := Values.encode sig.params (toVal p, toVal inputs, ())
  tx (some to) (Omegyu.Request.method sig data).data

private def creation (code : ByteArray) (k : Key .bls12381 2) : Envelope :=
  let args := Values.encode contract.ctorParams (toVal k, ())
  { tx none (code ++ wordBytes args) with gas := 8_000_000 }

def measurements (oracle : Oracle .prague) : Except String (List (String × Nat)) := do
  let image ← certified
  let program := image.program
  let some row := image.entries.find? (·.route == .method IVerifier.verifyProof.sig)
    | throw "missing verifier method"
  let some price := row.estimate | throw "missing verifier bound"
  -- Two G1 MSMs (three terms, then one) and a four-pair product.
  let charges : List (Nat × Nat) := [(12, 30_528), (12, 12_000), (15, 168_100)]
  unless price.calls == some (charges.map Prod.snd).sum && price.totalGas.isSome do
    throw "the verifier bound must include every native charge"
  let deployment ← execute oracle initial (creation program.creation key)
  unless deployment.success do throw "verifier deployment failed"
  let size := (deployment.settled.account deployment.target).code.size
  unless 0 < size && size ≤ 24_576 do throw "unexpected deployed code size"
  let mut w := deployment.settled
  let mut rows := [("runtime bytes", size), ("creation gas", deployment.gasUsed)]
  for (name, point, inputs, expected, calls) in [
      ("first", proof, #v[15, 5], some true, 3),
      ("repeat", proof, #v[15, 5], some true, 3),
      ("wrong signal", proof, #v[999, 5], some false, 3),
      ("wrong proof", tampered, #v[15, 5], some false, 3),
      ("scalar alias", proof, #v[Curve.bls12381.order + 15, 5], none, 0),
      ("last scalar", proof, #v[15, Curve.bls12381.order], none, 0),
      ("invalid point", { proof with a.x.high := 0xffffffffffffffffffffffffffffffff },
        #v[15, 5], none, 2),
      ("invalid pairing", { proof with b.x.c0.high := 0xffffffffffffffffffffffffffffffff },
        #v[15, 5], none, 3)] do
    let r ← execute oracle w (request deployment.target point inputs)
    w := r.settled
    match r.answer.result.visible, expected with
    | .returned data, some good =>
      unless data == wordBytes [if good then 1 else 0] do throw s!"{name} returned the wrong boolean"
    | .reverted _, none => pure ()
    | _, _ => throw s!"unexpected verifier result for {name}"
    unless r.usage.external.map (fun x => (x.target.toNat, x.used)) == charges.take calls do
      throw s!"unexpected BLS charges for {name}"
    unless decide (price.budget.Holds 0 r.events) do throw s!"exceeded verifier bound for {name}"
    rows := rows ++ [(name, r.gasUsed)]
  -- An instance with a different key must reject the original proof.
  let changed := { key with coefficients := #v[key.coefficients[1], key.coefficients[0]] }
  let other ← execute oracle w (creation program.creation changed)
  unless other.success do throw "second verifier deployment failed"
  let denied ← execute oracle other.settled (request other.target proof #v[15, 5])
  let .returned data := denied.answer.result.visible | throw "unexpected failure for new key"
  unless data == wordBytes [0] do throw "ignored constructor coefficients"
  return rows

private def embeddedKey : IVerifier.Impl where
  verifyProof := fixed .bls12381 key

def scenario (oracle : Oracle .prague) : Test := {
  name := "Groth16 BLS12-381 with an embedded or immutable verification key"
  check := do
    discard (measurements oracle)
    let image ← Compile.compile (embeddedKey.module.deployed "Verifier")
    let deployed ← execute oracle initial { tx none image.creation with gas := 8_000_000 }
    unless deployed.success do throw "embedded verifier deployment failed"
    for (point, expected) in [(proof, 1), (tampered, 0)] do
      let r ← execute oracle deployed.settled (request deployed.target point #v[15, 5])
      let .returned data := r.answer.result.visible | throw "embedded verifier reverted"
      unless data == wordBytes [expected] do throw "incorrect result for embedded key" }

end Tests.Verifier
