import Omegyu.Std.Immutable
import Omegyu.Logic.Encoding

/-! # Reading a supplied constructor value

Replacing the encoded value with an empty list broke the round trip.
The original declaration passed.
-/

namespace Omegyu

/-- The contract guarantees a fixed-width result. For a custom `Value`
instance the caller must also justify its conversion back to Lean. For a
given contract, `c.immutable α` at its own type is this reading by `rfl`. -/
theorem Contract.installed_withImmutable (C : Contract) (c : Context)
    (value : C.immutables.host)
    (inverse : C.immutables.value.ofVal (C.immutables.value.toVal value) = value := by rfl) :
    C.installed (c.withImmutable C value) = value :=
  (congrArg C.immutables.value.ofVal (C.immutables.ty.decode_encode _
    (C.immutables.ty.fits_of_static _ C.fixed))).trans inverse

end Omegyu
