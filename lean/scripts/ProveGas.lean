import Omegyu.Compile.Contract
import Omegyu.Check.Reduction
import Omegyu.Evm.Gas.Usage
import Omegyu.Lang.Call
import Examples.Storage.ExplicitLayout

/-!
# Exact bills for concrete bytecode

The two literals are built from the DSL when this file is elaborated.
The kernel checks the resource claims on their values.
-/

namespace Examples.ExplicitLayout.GasCost

open Omegyu Evm Evm.Gas

run_cmd do
  let .ok image := Compile.compile contract | throwError "could not compile ExplicitLayout"
  Omegyu.Check.literal `creation image.creation
  Omegyu.Check.literal `input (Omegyu.Request.method ITotals.add.sig [17]).data

-- An executable drift check, independent of the resource theorem.
#guard (Compile.compile contract).toOption.any (fun image => image.creation == creation)
#guard (Omegyu.Request.method ITotals.add.sig [17]).data == input

def deploy : Envelope := { sender := 11, to := none, gas := 200000, data := creation }

def series : Option (List Usage) := do
  let start ← (transact simulate deploy {} {}).toOption
  let t : Envelope := { sender := 11, to := some start.target, gas := 50000, data := input }
  let first ← (transact simulate t {} start.settled).toOption
  let next ← measure simulate t {} first.settled
  return [start.usage, first.usage, next]

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem cost :
    series = some [
      { gasUsed := 121221, stack := 3, memory := 10 },
      { gasUsed := 43874, stack := 10, memory := 0 },
      { gasUsed := 26774, stack := 10, memory := 0 }] := by
  decide +kernel

/-- The two calls send the same bytes. A price function of just those
bytes cannot predict both receipts. Reusing the first starting world
and updating the second receipt to match broke this proof. -/
theorem state_dependent (price : ByteArray → Nat) :
    series.map (fun xs => (xs.drop 1).map Usage.gasUsed) ≠ some ([input, input].map price) := by
  rw [cost]
  change some [43874, 26774] ≠ some [price input, price input]
  simp
  omega

#print axioms cost
#print axioms state_dependent

end Examples.ExplicitLayout.GasCost
