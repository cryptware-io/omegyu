import Omegyu.Compile.Abi

/-! Build the same output for published contracts and browser drafts. -/
namespace Omegyu.Site

def build (c : Contract) : Except String String := do
  let build ← c.build
  let program := build.program
  let hex := fun bytes => "0x" ++ Hex.encode bytes
  let selectors := c.methods.map fun m => hex (m.selector.toBytes.extract 28 32)
  let result := json% {
    artifact: $(build.artifact), selectors: $selectors,
    creationHash: $(hex (Keccak.hash program.creation)),
    runtimeHash: $(hex (Keccak.hash (program.template c.ctorResult)))
  }
  return result.compress

end Omegyu.Site
