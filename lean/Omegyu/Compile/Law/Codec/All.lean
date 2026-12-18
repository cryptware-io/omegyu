import Omegyu.Compile.Law.Codec.Array
import Omegyu.Compile.Law.Codec.Decode
import Omegyu.Compile.Law.Codec.Vector
import Omegyu.Compile.Law.Codec.Sum

/-!
# Decoding arbitrary lists of argument types

Recursing on the types discharges the component premises, including nested
dynamic arrays. `Setting.DecodeOk` specifies the emitted decoder when
lowering succeeds, with enough input for a selector and a calldata size
below 2^64. The run may exhaust memory.
-/

namespace Omegyu.Compile.Codec

open Sim

mutual
theorem componentLaw : (τ : Ty) → ComponentLaw τ
  | .uint n => componentLaw_static (.uint n) rfl
  | .int n => componentLaw_static (.int n) rfl
  | .address => componentLaw_static .address rfl
  | .bool => componentLaw_static .bool rfl
  | .fixed n => componentLaw_static (.fixed n) rfl
  | .wide k => componentLaw_static (.wide k) rfl
  | .bytes => componentLaw_text .bytes (.inl rfl)
  | .string => componentLaw_text .string (.inr rfl)
  | .array a => componentLaw_array a (componentLaw a)
  | .vector a n pos => componentLaw_vector a n pos (componentLaw a)
  | .tuple τs ns => componentLaw_tuple τs ns (membersLaw τs)
  | .sum τs ns l => componentLaw_sum τs ns l (membersLaw τs)

theorem membersLaw : (τs : List Ty) → MembersLaw τs
  | [] => membersLaw_nil
  | τ :: τs => membersLaw_cons τ τs (componentLaw τ) (membersLaw τs)
end

/-- The decoder agrees with `Values.read` on calldata after the selector. -/
theorem decodeOk (S : Setting) (τs : List Ty) : S.DecodeOk τs :=
  decodeOk_of S τs fun τ _ => componentLaw τ

end Omegyu.Compile.Codec
