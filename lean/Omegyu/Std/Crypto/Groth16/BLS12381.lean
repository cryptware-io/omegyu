import Omegyu.Std.Crypto.Groth16.Basic

/-! # BLS12-381 operations for Groth16 -/

namespace Omegyu.Std.Groth16

open Precompile.BLS12381

def BLS12381.order : U256 :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- EIP-2537 batches the offset and all coefficients in one MSM.
Multiplying A by r − 1 checks its subgroup and negates it without
subtracting 381-bit coordinates in the contract. -/
def Curve.bls12381 : Curve where
  Base := Precompile.BLS12381.Base
  Twist := Precompile.BLS12381.Twist
  baseTy := Ty.of Precompile.BLS12381.Base
  twistTy := Ty.of Precompile.BLS12381.Twist
  baseValue := inferInstance
  twistValue := inferInstance
  order := BLS12381.order
  admissible _ := true
  validate _ := pure ()
  linear offset terms := g1Msm ((offset, 1) :: terms)
  negate a := g1Msm [(a, .const (BLS12381.order - 1))]
  pairing pairs nonempty := Precompile.BLS12381.pairing pairs nonempty

end Omegyu.Std.Groth16
