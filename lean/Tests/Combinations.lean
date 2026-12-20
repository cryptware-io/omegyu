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
code. `Check.Net` compares the source, optimized IR and emitted bytecode
with a Prague execution budget. A full transaction checks the expected
return or revert data from the same starting world. Run the unmetered
comparison too when the outcome is independent of child gas.
-/

namespace Tests.Combinations

def tests : List Test :=
  Calls.tests ++ Frames.tests ++ Install.tests ++ Matrix.tests ++ Packed.tests ++
    Pressure.tests ++ Values.tests

end Tests.Combinations
