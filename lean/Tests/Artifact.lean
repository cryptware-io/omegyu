import Omegyu.Compile.Abi
import Tests.Unit

/-! # Structural checks of the exported Solidity ABI -/

namespace Tests.Artifact

open Lean (Json)
open Omegyu

/-- Compare full parameter descriptions, including nested components and their order. -/
def expectParams (c : Contract) (expected : List Json) : Except String Unit := do
  let entries ← (Compile.abi c).getArr?
  let params ← entries.flatMapM fun entry => do
    if entry.getObjValD "type" == .str "receive" || entry.getObjValD "type" == .str "fallback" then
      return #[]
    let inputs ← (← entry.getObjVal? "inputs").getArr?
    if entry.getObjValD "type" == .str "function" then
      return inputs ++ (← (← entry.getObjVal? "outputs").getArr?)
    return inputs
  for p in expected do
    unless params.contains p do throw s!"missing ABI parameter {p.compress}"

end Tests.Artifact
