import Examples.Assets.Wrapped

/-!
# Standalone evidence for the Wrapped runtime

The checked build in Wrapped already carries its certificate on success.
For proofs about concrete bytes, ask the kernel to check the inferred
table independently. This costs more than checking the build function.
-/

namespace Examples.Wrapped

open Omegyu

-- The length distinguishes byte strings with the same packed number.
run_cmd do
  Check.literal `emptyCode ByteArray.empty
  Check.literal `paddedCode ⟨#[0x5b, 0x61, 0x01, 0x00, 0x00]⟩

example : emptyCode.size = 0 ∧ paddedCode = ⟨#[0x5b, 0x61, 0x01, 0x00, 0x00]⟩ := by
  decide +kernel

def budgets : contract.Budgets := by certify_image certified

end Examples.Wrapped
