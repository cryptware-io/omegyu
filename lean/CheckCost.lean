import Examples.Storage.ExplicitLayout
import Examples.Assets.Wrapped
import Omegyu.Std.ERC.Vault
import Omegyu.Compile.Contract

/-!
# Cost of checking generated code

Run `lake exe checkCost` for native timings. Replay each check on the
same inputs as the compiler, for both runtime and creation. Compare the
prepared bytes with a fresh compilation before timing. No checker is
disabled in the compiler.
-/

open Omegyu Omegyu.Compile

namespace CheckCost

abbrev Task := Unit → Except String Unit

structure Checks where
  sharing : Task
  emission : Task
  assembly : Task
  decoding : Task
  bytes : ByteArray

def prepare (c : Contract) (piece : LowerM Ir.Code) (size : Nat) : Except String Checks := do
  let (raw, g) ← piece.run { slots := slots c }
  let original := raw.improve
  let shared := Ir.Outline.search original { left := Emit.leftover }
  let sharing : Task := fun _ => do
    unless Ir.Outline.valid original shared do throw "sharing fell back"
  sharing ()
  let program := shared.improve.fuse
  let emitted ← Emit.emission program g.scratch size
  let emission : Task := fun _ =>
    let cert := Emit.Check.certificate emitted (32 * ((g.scratch + 31) / 32)) size
    Emit.Check.verdict program emitted.code cert
  emission ()
  let improved := Assembly.optimise emitted.code
  let assembly : Task := fun _ => do
    if improved != emitted.code && !Assembly.Check.check emitted.code improved then
      throw "assembly optimisation fell back"
  assembly ()
  let bytes ← Evm.assemble improved
  let decoding : Task := fun _ => do
    unless Evm.decodesBack improved bytes do throw "decoding failed"
  decoding ()
  return { sharing, emission, assembly, decoding, bytes }

/-- Keep repeated applications inside the timed loop, including when
compiled to native code with closed expressions lifted. -/
@[noinline] def batch (task : Task) (count : Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  for _ in [:count] do IO.ofExcept (task ())
  return ((← IO.monoNanosNow) - start) / count

/-- Median nanoseconds per iteration. Aim for 10 ms per batch. -/
def timed (task : Task) : IO Nat := do
  let warm ← batch task 3
  let count := max 1 (min 10000 (10000000 / max 1 warm))
  let samples ← (List.range 9).mapM fun _ => batch task count
  return (samples.mergeSort)[4]!

-- Keep the byte comparison outside the timing loop. Otherwise common
-- subexpression elimination can reuse its compilation on every iteration.
@[noinline] def compileOnce (c : Contract) (_ : Unit) : Except String Unit :=
  (compile c).map fun _ => ()

def measure (c : Contract) : IO Unit := do
  let run ← IO.ofExcept (prepare c (runtime c) 0)
  let init ← IO.ofExcept (prepare c (creation c run.bytes.size) run.bytes.size)
  let actual ← IO.ofExcept (compile c)
  unless actual.runtime == run.bytes && actual.creation == init.bytes ++ run.bytes do
    throw (IO.userError s!"{c.name} differs from compile")
  let full ← timed (compileOnce c)
  let both := fun (get : Checks → Task) => timed fun _ => do
    get run ()
    get init ()
  let sharing ← both Checks.sharing
  let emission ← both Checks.emission
  let assembly ← both Checks.assembly
  let decoding ← both Checks.decoding
  IO.println <| s!"{c.name} {actual.runtime.size} {actual.creation.size} {full} " ++
    s!"{sharing} {emission} {assembly} {decoding}"

end CheckCost

def main : IO Unit := do
  IO.println <| "contract runtime_bytes creation_bytes compile_ns " ++
    "sharing_ns emission_ns assembly_ns decoding_ns"
  for c in [Examples.ExplicitLayout.contract, Examples.Wrapped.contract, Omegyu.Std.Vault.contract] do
    CheckCost.measure c
