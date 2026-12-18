import Omegyu.Check.Reduction
import Tests.Gas.Native

/-! A literal DoubleHash runtime and two supplied SHA-256 answers.
The kernel evaluates dispatch, both STATICCALLs, their pricing and
the return path. The hash outputs are inputs to the theorem. -/

namespace Examples.DoubleHash.GasCost

open Omegyu Evm Evm.Gas Tests.Gas.Native

run_cmd do
  let .ok image := Compile.compile contract | throwError "could not compile DoubleHash"
  Check.literal `runtime image.runtime
  Check.literal `input hashInput

#guard (Compile.compile contract).toOption.any (fun image => image.runtime == runtime)
#guard input == hashInput

def invoke : Envelope := { sender := 21, to := some 22, gas := 50000, data := input }

def bill : Option Usage :=
  measure (Prague.Precompile.table.oracle hashes) invoke {} (World.installCode {} 22 runtime)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem cost : bill = some {
    gasUsed := 22777, stack := 13, memory := 12,
    external := [⟨2, 27627, 72, by decide⟩, ⟨2, 27110, 72, by decide⟩] } := by
  decide +kernel

#print axioms cost

end Examples.DoubleHash.GasCost
