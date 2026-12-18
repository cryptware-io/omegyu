import Examples.Crypto.Verifier
import Omegyu.Compile.Law.Inventory
import Omegyu.Logic.Handler
import Omegyu.Logic.Encoding
import Omegyu.Std.Crypto.Groth16.BLS12381.Law

/-!
# The installed Groth16 verifier

Trust the verification key and the setup. The arithmetic premise covers
only the BLS precompiles, including their subgroup and encoding rules.

Mutation checks with passing controls. Removing the MSM destination failed
the restriction on `contract`. Reclassifying verification as a write broke `routes`.
Rejecting every key broke `configured`. Returning false unconditionally
broke `verifies`. The vector checks reject substituting a different product
for the valid equation or the original product for either invalid side.
-/

namespace Examples.Verifier

open Omegyu Omegyu.Std.Groth16

/-- The deployment exposes a single view and has no payable fallback. -/
theorem routes : Compile.Dispatch contract
    [{ IVerifier.verifyProof.sig with mutability := .view }] :=
  { methods := rfl, receive := rfl }

variable {c : Context} {s : State}

/-- The constructor keeps exactly the supplied verification key. -/
theorem configured (key : Key .bls12381 2) :
    (Fn.apply contract.ctor (toVal key, ())).run c s = .ok (toVal key, s) := rfl

/-- With the constructor's key and the specified curve operations, the
public method returns the pairing comparison and preserves state. -/
theorem verifies {GT : Type} [DecidableEq GT] {ops : BLS12381.Arithmetic GT}
    (key : Key .bls12381 2) (p : Proof .bls12381) (xs : Vector U256 2) {answer : Bool}
    (installed : c.immutables = (Ty.of (Key .bls12381 2)).encode (toVal key))
    (curves : BLS12381.Implements ops c s) (result : equation ops.model key p xs = some answer) :
    (contract.handler IVerifier.verifyProof.sig).run (toVal p) (toVal xs) c s =
      .ok (answer, s) := by
  change (verifier .bls12381 (.var ((Ty.of (Key .bls12381 2)).decode c.immutables)) (.var (toVal p))
    (.var (toVal xs))).toStmt.run c s = _
  rw [installed, Ty.decode_encode _ _ (Ty.fits_of_static _ _ rfl)]
  exact verifier_eq (by decide) curves.correct key p xs result

end Examples.Verifier
