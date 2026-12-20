import Tests.Combinations.Calls
import Tests.Combinations.Frames
import Tests.Combinations.Install
import Tests.Combinations.Matrix
import Tests.Combinations.Packed
import Tests.Combinations.Pressure
import Tests.Combinations.Values

/-!
# Compiler regression tests across DSL features

Compile and run each scenario on Prague with and without outlining repeated
code. `Check.Net` compares the source, optimized IR and emitted bytecode on
ordinary method calls. Replay each input as a metered transaction from the
same initial world and check the expected return or revert data.

`Frames.readOnly` checks the IR and EVM directly for effects forbidden in a
static child frame. `Calls.exhausted` uses the metered EVM to observe a child
with no gas. Both cases lie outside the source oracle's assumptions.
-/

namespace Tests.Combinations

def tests : List Test :=
  Calls.tests ++ Frames.tests ++ Install.tests ++ Matrix.tests ++ Packed.tests ++
    Pressure.tests ++ Values.tests

end Tests.Combinations
