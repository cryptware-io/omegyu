/-!
# Bit ranges in one storage word

The DSL projections and storage layout description share this checked plan.
-/

namespace Omegyu.Std

structure Bits where
  offset : Nat
  width : Nat
  deriving Repr, DecidableEq

abbrev Bits.Fits (b : Bits) : Prop := b.offset + b.width ≤ 256

abbrev Bits.Apart (a b : Bits) : Prop :=
  a.offset + a.width ≤ b.offset ∨ b.offset + b.width ≤ a.offset ∨ a.width = 0 ∨ b.width = 0

/-- Manual and inferred offsets satisfy the same checks. -/
structure Packing where
  fields : List Bits
  fits : ∀ b ∈ fields, b.Fits := by decide
  apart : fields.Pairwise Bits.Apart := by decide

end Omegyu.Std
