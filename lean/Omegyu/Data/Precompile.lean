import Omegyu.Data.Word

/-! # Addresses shared by typed precompile calls and execution pricing -/

namespace Omegyu.Std.Precompile

inductive Target where
  | ecRecover | sha256 | ripemd160 | identity | modExp
  | bn254Add | bn254Mul | bn254Pairing | blake2f | pointEvaluation
  | g1Add | g1Msm | g2Add | g2Msm | blsPairing | mapFp | mapFp2 | p256Verify
  deriving DecidableEq, Repr, Inhabited

def Target.address : Target → Address
  | .ecRecover => 1
  | .sha256 => 2
  | .ripemd160 => 3
  | .identity => 4
  | .modExp => 5
  | .bn254Add => 6
  | .bn254Mul => 7
  | .bn254Pairing => 8
  | .blake2f => 9
  | .pointEvaluation => 10
  | .g1Add => 11
  | .g1Msm => 12
  | .g2Add => 13
  | .g2Msm => 14
  | .blsPairing => 15
  | .mapFp => 16
  | .mapFp2 => 17
  | .p256Verify => 256

end Omegyu.Std.Precompile
