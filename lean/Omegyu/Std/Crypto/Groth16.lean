import Omegyu.Std.Crypto.Groth16.BN254
import Omegyu.Std.Crypto.Groth16.BLS12381

/-!
# Groth16 on BN254 and BLS12-381

Use `Key .bn254 n` or `Key .bls12381 n` for a key with `n` public signals.
Use `fixed` for a key embedded at compile time and `verifier` for one
supplied at deployment. Both use the same four-pair check.
-/
