import Omegyu.Dsl.Budgets
import Omegyu.Dsl.Deriving.Interface
import Omegyu.Std.Crypto.Groth16
import Omegyu.Std.Security.Restricted

/-!
# A Groth16 verifier for two public inputs

Deploy one instance per trusted verification key. The contract stores the
key in its runtime image. Anyone can submit a proof and two public signals.
Only deploy a key you have checked against the intended circuit and setup.
-/

namespace Examples.Verifier

open Omegyu Omegyu.Dsl Omegyu.Std Omegyu.Std.Groth16

structure IVerifier where
  verifyProof (proof : Proof .bls12381) (signals : Vector U256 2) : View Bool
  deriving Interface

def setup : Constructor [Key .bls12381 2] (Key .bls12381 2) := fun key => pure key

def impl : IVerifier.Impl.Given (Key .bls12381 2) where
  verifyProof proof signals := do
    let key ← immutable
    verifier .bls12381 key proof signals

def contract : RestrictedContract :=
  impl.module.deployed "Verifier" setup
    |>.restrict fun _ =>
      .readOnly [Precompile.Target.g1Msm.address, Precompile.Target.blsPairing.address]

-- The ceiling includes two G1 multi-scalar multiplications and a four-pair check.
def certified := certify_equations contract [
  .method IVerifier.verifyProof.sig (.total 229_710) ]

end Examples.Verifier
