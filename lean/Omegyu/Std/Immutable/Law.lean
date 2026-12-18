import Omegyu.Std.Immutable
import Omegyu.Logic.Encoding

/-! # Reading a supplied constructor value

Replacing the encoded value with an empty list broke the round trip.
The original declaration passed.
-/

namespace Omegyu

/-- The contract guarantees a fixed-width result. For a custom `Value`
instance the caller must also justify its conversion back to Lean. -/
theorem Context.immutable_withImmutable (c : Context) (C : Contract) {α : Type} {τ : Ty}
    [Value α τ] (value : α) (result : C.ctorResult = τ := by rfl)
    (inverse : ofVal (toVal value) = value := by rfl) :
    (c.withImmutable C value result).immutable α = value := by
  have fixed : τ.dynamic = false := result ▸ C.fixed
  exact (congrArg (ofVal (α := α)) (τ.decode_encode (toVal value)
    (τ.fits_of_static _ fixed))).trans inverse

end Omegyu
