/-!
# Tests as values

A test is a name and a check that fails with a message.
-/

namespace Tests

structure Test where
  name : String
  check : Except String Unit

/-- Fails unless the two values are equal. -/
def expect [BEq α] [ToString α] (what : String) (actual expected : α) : Except String Unit :=
  unless actual == expected do
    throw s!"{what}: got {actual}, expected {expected}"

/-- Runs the tests and prints each result; the number that failed. -/
def run (tests : List Test) : IO Nat := do
  let mut failed := 0
  for test in tests do
    match test.check with
    | .ok () => IO.println s!"ok    {test.name}"
    | .error message =>
      failed := failed + 1
      IO.println s!"FAIL  {test.name}\n      {message}"
  return failed

/-- A sequence of numbers fixed by its seed, for inputs a test generates. -/
structure Gen where
  seed : Nat

namespace Gen

/-- The next number below `bound`, and the generator after it. -/
def next (g : Gen) (bound : Nat) : Nat × Gen :=
  let seed := (g.seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  ((seed >>> 16) % bound.max 1, ⟨seed⟩)

end Gen
end Tests
