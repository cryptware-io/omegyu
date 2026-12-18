/-!
# Native curve operations

This library depends only on Lean's runtime. Lake can load it for evaluation
without compiling the EVM and its proofs into a shared library.
Use `OmegyuNative` for typed curve operations and Prague execution.
-/

namespace Omegyu.Crypto.Gnark.FFI

@[extern "omegyu_member"]
opaque member (curve group : UInt8) (p : @& ByteArray) : Option Bool
@[extern "omegyu_add"]
opaque add (curve : UInt8) (p q : @& ByteArray) : Option ByteArray
@[extern "omegyu_mul"]
opaque mul (curve : UInt8) (p scalar : @& ByteArray) : Option ByteArray
@[extern "omegyu_pair"]
opaque pair (curve : UInt8) (ps qs : @& ByteArray) : Option Bool
@[extern "omegyu_recover"]
opaque recover (hash : @& ByteArray) (parity : UInt8) (r s : @& ByteArray) :
  Option (Option ByteArray)

@[extern "omegyu_bls_member"]
opaque blsMember (group : UInt8) (subgroup : Bool) (p : @& ByteArray) : Option Bool
@[extern "omegyu_bls_add"]
opaque blsAdd (group : UInt8) (p q : @& ByteArray) : Option ByteArray
@[extern "omegyu_bls_msm"]
opaque blsMsm (group : UInt8) (ps scalars : @& ByteArray) : Option ByteArray
@[extern "omegyu_bls_pair"]
opaque blsPair (ps qs : @& ByteArray) : Option Bool
@[extern "omegyu_bls_map"]
opaque blsMap (group : UInt8) (u : @& ByteArray) : Option ByteArray

end Omegyu.Crypto.Gnark.FFI
