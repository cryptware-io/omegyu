import Lean.Data.Json
import Omegyu.Compile.Resources.Prague
import Omegyu.Data.Hex

/-! Replay the Omegyu half of the Solidity comparison in the Lean Prague VM.
Every transaction starts in the preceding receipt's settled world. -/

open Lean Omegyu Evm Evm.Gas

private structure SampleTx where
  sender : String
  target : String
  create : Bool
  data : String
  time : Nat
  gas : Nat
  success : Bool
  output : String
  deriving FromJson

private structure Scenario where
  name : String
  actors : List String
  steps : List SampleTx
  deriving FromJson

private def bytes (value : String) : Except String ByteArray := do
  let some data := Hex.decode value | throw "Expected hexadecimal bytes."
  return data

private def address (value : String) : Except String Address := do
  let data ← bytes value
  unless data.size = 20 do throw "Expected a 20-byte address."
  return Address.ofWord (U256.ofBytes data)

private def replay (scenario : Scenario) : Except String Unit := do
  let mut world : Evm.World := {}
  for who in scenario.actors do
    world := world.credit (← address who) (10_000 * 10 ^ 18)
  for step in scenario.steps, index in [:scenario.steps.length] do
    let target ← address step.target
    let time := BitVec.ofNat 256 step.time
    let block : Block := { number := time, timestamp := time, chainId := 31337 }
    let tx : Envelope := {
      sender := ← address step.sender
      to := if step.create then none else some target
      gas := 10_000_000
      data := ← bytes step.data
      tx := { gasPrice := 2_000_000_000 } }
    let .ok receipt := transact Omegyu.Compile.Calls.prague.oracle tx block world
      | throw s!"{scenario.name} transaction {index} was rejected."
    let output ← match receipt.answer with
      | ⟨_, .returned out .., _⟩ | ⟨_, .reverted out, _⟩ => pure out
      | ⟨_, .failed _, _⟩ => throw s!"{scenario.name} transaction {index} halted."
    unless receipt.success = step.success && receipt.target = target &&
        output == (← bytes step.output) && receipt.gasUsed = step.gas do
      throw s!"{scenario.name} transaction {index} disagreed with revm. Lean charged {receipt.gasUsed}, revm charged {step.gas}."
    world := receipt.settled

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Expected a path to the comparison transactions.")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let cases : List Scenario ← IO.ofExcept (fromJson? json)
  for c in cases do
    IO.ofExcept (replay c)
    IO.println s!"{c.name} matched revm for {c.steps.length} transactions."
