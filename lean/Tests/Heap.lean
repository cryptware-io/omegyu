import Omegyu.Check
import Omegyu.Compile.Law.Sound
import Tests.Interop

/-!
# Allocations end below 2 ^ 64

Lowered code allocates as Solidity does: an allocation that would end past
`2 ^ 64 - 1`, or wrap around, fails with `Panic(0x41)` (`Compile.allocate`).
The greeter of `Tests/Interop.lean` concatenates strings, returns an array
and encodes a struct that holds a string.  Its intermediate code, as the
optimiser leaves it, is run by `Ir.Code.run` with the emitter's cells
guarded: from a heap just below `2 ^ 64` and one near `2 ^ 256` it panics,
and from the heap's start and one well below the bound it answers.  Then
the check's three forms are run at their bounds.  With the check removed
from `Compile.allocate` (made and undone on 2026-12-13), every case of
both tests that expects the panic fails: the greeter answered from the
heap just below `2 ^ 64`, writing past it, and touched the cells from the
heap near `2 ^ 256`.
-/

namespace Tests.Heap

open Omegyu Omegyu.Check
open Tests.Interop (greeter IGreeter Entry reply alice greeterAt)

/-- The greeter's intermediate code as the compiler optimises it, the cells
the emitter keeps its words in and where its heap starts. -/
def lowered : Except String (Ir.Code × Ir.Cells × Nat) := do
  let (program, scratch) ← Compile.lowered (Compile.slots greeter) (Compile.runtime greeter)
  let frame := 32 * ((scratch + 31) / 32)
  return (program, ⟨frame, frame + 32⟩, frame + 32)

/-- What code does with call data from a heap, the cells guarded and no
other account called. -/
def run (code : Ir.Code) (cells : Ir.Cells) (heap : Nat) (data : ByteArray) : Ir.Outcome :=
  code.run
    { address := greeterAt, caller := alice, origin := alice, callvalue := 0, calldata := data
      block := { timestamp := 0, number := 0 }, call := fun _ _ _ _ m => .returned .empty m
      create := fun _ _ _ m => (0, .empty, m), cells := some cells }
    {} { heap }

/-- How a run ended, as `Ended` shows it, or how it failed. -/
def shown : Ir.Outcome → String
  | .returned data _ => toString (Ended.returned data)
  | .reverted data => toString (Ended.reverted data)
  | .deployed _ => "deployed"
  | .failed => "failed"
  | .initCodeSize => "oversized init code"
  | .touched => "touched the emitter's cells"
  | .limited d =>
    letI : Decidable d.Exceeds := by cases d <;> unfold Ir.Demand.Exceeds <;> infer_instance
    if d.Exceeds then "capacity exceeded" else s!"unjustified failure at {repr d}"

/-- Solidity's failure when memory runs out. -/
def outOfMemory : String := "capacity exceeded"

/-- The data of a call of a method with typed arguments. -/
def request (sig : Sig) (args : Values sig.params) : ByteArray :=
  calldata sig.name sig.params (Values.encode sig.params args)

def utf8 (s : String) : List UInt8 := s.toUTF8.toList

def long : String := String.ofList (List.replicate 70 'y')

/-- Calls that allocate, each with its answer. -/
def calls : List (String × ByteArray × String) :=
  [ ("a concatenation", request IGreeter.greet.sig (utf8 "Ada", ()),
      toString (reply .string (utf8 "hello, Ada"))),
    ("an array result", request IGreeter.greetMany.sig ([utf8 "Ada", utf8 long], ()),
      toString (reply (.array .string) [utf8 "hello, Ada", utf8 ("hello, " ++ long)])),
    ("the encoding of a struct with a string",
      request IGreeter.greetEntry.sig ((alice, utf8 long, 7, ()), ()),
      toString (reply Entry (alice, utf8 ("hello, " ++ long), 8, ()))) ]

/-- Fails with every case, a name, how it ended and its answer, that did
not end as its answer. -/
def expectEach (cases : List (String × String × String)) : Except String Unit := do
  let wrong := cases.filterMap fun (what, got, answer) =>
    if got == answer then none else some s!"{what}: got {got}, expected {answer}"
  unless wrong.isEmpty do throw (String.intercalate "\n      " wrong)

def bounded : Test :=
  { name := "heap: allocated memory ends below 2 ^ 64, or the call fails with Panic(0x41)"
    check := do
      let (code, cells, base) ← lowered
      expectEach <| calls.flatMap fun (what, data, answer) =>
        [ (s!"{what}, from the heap's start", shown (run code cells base data), answer),
          (s!"{what}, from a heap well below 2 ^ 64",
            shown (run code cells (2 ^ 64 - 4096) data), answer),
          (s!"{what}, from a heap just below 2 ^ 64",
            shown (run code cells (2 ^ 64 - 32) data), outOfMemory),
          (s!"{what}, from a heap near 2 ^ 256",
            shown (run code cells (2 ^ 256 - 64) data), outOfMemory) ] }

/-- Code that allocates `size` bytes, writes 7 at their start and returns
that word. -/
def probe (size : Ir.Expr) : Except String Ir.Code :=
  (·.1) <$> (Compile.allocate size fun p =>
    pure (.mstore p (Compile.lit 7) (.ret p (Compile.lit 32)))).run {}

/-- A size the code reads from the first word of the call data. -/
def given : Ir.Expr := .input .calldata (Compile.lit 0)

def word (n : Nat) : ByteArray := wordBytes [BitVec.ofNat 256 n]

def checks : Test :=
  { name := "heap: each form of the check of an allocation, at its bounds"
    check := do
      let seven := toString (Ended.returned (word 7))
      let cells : Ir.Cells := ⟨0x40, 0x60⟩
      let cases : List (String × Ir.Expr × Nat × Nat × String) :=
        [ ("no byte, ending at the bound", Compile.lit 0, 0, 2 ^ 64 - 1, seven),
          ("no byte, past it", Compile.lit 0, 0, 2 ^ 64, outOfMemory),
          ("64 bytes known now, ending at the bound", Compile.lit 64, 0, 2 ^ 64 - 65, seven),
          ("64 bytes known now, past it", Compile.lit 64, 0, 2 ^ 64 - 64, outOfMemory),
          ("64 bytes known now, near 2 ^ 256", Compile.lit 64, 0, 2 ^ 256 - 32, outOfMemory),
          ("2 ^ 64 bytes known now", Compile.lit (2 ^ 64), 0, 0x60, outOfMemory),
          ("64 bytes given, ending at the bound", given, 64, 2 ^ 64 - 65, seven),
          ("64 bytes given, past it", given, 64, 2 ^ 64 - 64, outOfMemory),
          ("2 ^ 64 - 0x61 bytes given, ending at the bound", given, 2 ^ 64 - 0x61, 0x60, seven),
          ("2 ^ 64 - 0x60 bytes given, past it", given, 2 ^ 64 - 0x60, 0x60, outOfMemory),
          ("2 ^ 256 - 1 bytes given, wrapping around", given, 2 ^ 256 - 1, 0x60, outOfMemory),
          ("64 bytes given, wrapping around", given, 64, 2 ^ 256 - 32, outOfMemory) ]
      let mut ran := []
      for (what, size, data, heap, answer) in cases do
        ran := ran ++ [(what, shown (run (← probe size) cells heap (word data)), answer)]
      expectEach ran }

/-- An explicit panic in the source has exactly the same bytes on the wire
but can never count as compiler exhaustion. -/
example : ¬(Ir.Outcome.reverted (Ir.panicData 0x41)).Exhausted := by
  intro impossible
  cases impossible

/-- The last representable cursor fits. The next byte does not. -/
example : ¬(Ir.Outcome.limited (.allocation (2 ^ 64 - 33) 32)).Exhausted ∧
    (Ir.Outcome.limited (.allocation (2 ^ 64 - 32) 32)).Exhausted := by
  simp only [Ir.Outcome.Exhausted, Ir.Demand.Exceeds]
  decide

/-- Check the diagnostic before and after IR optimization. The machine
must read the operands of the actual failing check. -/
def evidence : Test :=
  { name := "heap: limit evidence records the evaluated request"
    check := do
      let heap := 2 ^ 64 - 32
      let cells : Ir.Cells := ⟨0x40, 0x60⟩
      let check (code : Ir.Code) (d : Ir.Demand) : Except String Unit := do
        for c in [code, code.optimise, code.optimiseShared] do
          let .limited actual := run c cells heap (word 64) | throw "no capacity failure"
          unless actual == d do throw s!"got {repr actual}, expected {repr d}"
      check (← probe given) (.allocation heap 64)
      let (cursor, _) ← (Compile.Codec.advance given (Compile.lit (2 ^ 64 - 53))
        fun _ => pure .stop).run {}
      check cursor (.encoding (2 ^ 64 - 53) 64)
      let (fixed, _) ← (Compile.needsSpace (2 ^ 256 + 16) (pure .stop)).run {}
      check fixed (.minimum (2 ^ 256 + 16))
      let max := 2 ^ 256 - 1
      let (append, _) ← (Compile.snoc 0 (Compile.lit 0) [] fun _ => pure .stop).run {}
      check (.mstore (Compile.lit 0) (Compile.lit max) append) (.length max)
      let explicit : Code Compile.Words .unit Unit := panicWith 0x41
      let (source, _) ← (Compile.stmt explicit.toUnit (fun _ => pure .stop) true).run {}
      let .reverted data := run source cells heap .empty | throw "misclassified explicit panic"
      unless data == Ir.panicData 0x41 do throw "wrong explicit panic bytes" }

/-- The former unconstrained panic is impossible even with rollback. -/
example (w : Evm.World) :
    ¬Compile.Ended w false (fun _ => False) (fun _ => False)
      ⟨.reverted (Ir.panicData 0x41), w⟩ := by
  intro h
  exact h.of_fits rfl (fun _ impossible => False.elim impossible)

/-- Run the assembled bytes across the boundary. The probe only touches
the first word, even when the end cursor is the last representable one.
Writes in both storage regions survive exactly the successful calls. -/
def emitted : Test :=
  { name := "heap: assembled code returns the last fitting allocation and rolls back an overrun"
    check := do
      let program := Ir.Code.sstore .persistent (.lit 0) (.lit 1) <|
        .sstore .transient (.lit 0) (.lit 2) (← probe given)
      let start := (({} : Evm.World).sstore greeterAt 0 3).tstore greeterAt 0 4
      for share in [false, true] do
        let (asm, cert) ← Compile.Emit.emittedChecked (Compile.optimised .prague share program) 64
        let code ← Compile.assembled asm
        let firstBad := 2 ^ 64 - cert.heapBase
        for n in [32, firstBad - 1, firstBad, 2 ^ 256 - 1] do
          let r := Evm.execute 1000 {}
            { self := greeterAt, caller := alice, origin := alice, code, data := word n } start
          let fits := n < firstBad
          match r.outcome with
          | .returned data => unless fits && data == word 7 do throw s!"unexpected return for {n}"
          | .reverted data =>
            unless !fits && data == Ir.panicData 0x41 do throw s!"unexpected revert for {n}"
          | .failed _ => throw s!"machine failure for {n}"
          unless r.world.sload greeterAt 0 == (if fits then 1 else 3) &&
              r.world.tload greeterAt 0 == (if fits then 2 else 4) do
            throw s!"wrong storage after allocating {n} bytes" }

def tests : List Test := [bounded, checks, evidence, emitted]

end Tests.Heap
