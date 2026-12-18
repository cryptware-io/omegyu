import OmegyuFFI
import Omegyu.Evm.Prague.Precompile.Compute
import Omegyu.Evm.Gas.Transaction

/-!
# Execute Prague transactions with gnark-crypto

The native provider supplies deterministic curve operations. Lean checks
the input formats and gas, then interprets the results. Foreign code
provides no proof terms.
-/

namespace Omegyu.Crypto.Gnark

open FFI

private def groupTag : Group → UInt8
  | .g1 => 1
  | .g2 => 2

private def tag : Curve → UInt8
  | .bn254 => 0
  | .bls381 => 1

/-- The curve provider for signature recovery and elliptic curve precompiles. -/
def curves : Curves where
  bls := {
    member := fun g => blsMember (groupTag g)
    add := fun g => blsAdd (groupTag g)
    msm := fun g => blsMsm (groupTag g)
    pair := blsPair
    map := fun g => blsMap (groupTag g) }
  member c g := member (tag c) (groupTag g)
  add c := add (tag c)
  mul c := mul (tag c)
  pair c := pair (tag c)
  recover := recover

end Omegyu.Crypto.Gnark

namespace Omegyu.Evm.Prague

/-- Run the Prague precompile table with the native curve provider. -/
def nativeOracle : Gas.Oracle .prague := Precompile.oracle Crypto.Gnark.curves

end Omegyu.Evm.Prague
