import Omegyu.Evm.Asm.Decode
import Tests.Unit

/-!
# The machine and the assembler's check

Known answers for what the machine does differently from a real node or
from its earlier form: a callee that runs out of steps or overflows its
stack ends the whole transaction for every fuel, other failures of a callee
still resume its caller with 0, calls nest 1024 deep, the limits are a
parameter, and faults read as before.  And `decodesBack` accepting what
`assemble` lays out, for every form of instruction, pushes of every width,
labels one and two bytes wide and pushes of the end, and refusing changed
bytes.
-/

namespace Tests.Machine

open Omegyu Omegyu.Evm

/-- The bytes of some instructions. -/
def bytesOf (ops : List Op) : ByteArray := ops.foldl (fun out op => out ++ op.encode) .empty

/-- The shortest push of a number. -/
def lit (n : Nat) : Op := Op.pushWord (BitVec.ofNat 256 n)

/-- `PUSH0`. -/
def push0 : Op := .push 0 0

/-- A world with code at some addresses. -/
def worldOf (accounts : List (Nat × List Op)) : World :=
  { accounts := accounts.foldl (init := {}) fun m (a, ops) =>
      m.insert (BitVec.ofNat 160 a) { code := bytesOf ops } }

/-- A call of the code at an address. -/
def callOf (w : World) (a : Nat) : Message :=
  let self := BitVec.ofNat 160 a
  { self, code := (w.account self).code, caller := 1, origin := 1 }

def describe : Outcome → String
  | .returned data => s!"returned {data.toList}"
  | .reverted data => s!"reverted {data.toList}"
  | .failed fault => s!"failed {fault}"

/-- Calls the account at 2 with no value and returns the word the call left. -/
def caller : List Op :=
  [push0, push0, push0, push0, push0, lit 2, .gas, .call,
    push0, .mstore, lit 32, push0, .return]

/-- Runs `caller` against a callee for some fuel, under some limits. -/
def runCaller (callee : List Op) (fuel : Nat) (limits : Limits := .machine) : Result :=
  let w := worldOf [(1, caller), (2, callee)]
  execute fuel {} (callOf w 1) w limits

/-- The 32 bytes of a word. -/
def wordBytes (n : Nat) : String := s!"returned {(U256.toBytes (BitVec.ofNat 256 n)).toList}"

def callTests : List Test :=
  let loop := [.jumpdest, push0, .jump]
  let grow := [.jumpdest, push0, push0, .jump]
  [ { name := "a callee that returns leaves 1"
      check := expect "outcome" (describe (runCaller [.stop] 100).outcome) (wordBytes 1) }
  , { name := "a callee that fails otherwise leaves 0"
      check := expect "outcome" (describe (runCaller [.invalid] 100).outcome) (wordBytes 0) }
  , { name := "a callee that runs out of steps ends the transaction, for every fuel"
      check := do
        for fuel in [10, 100, 1000, 5000] do
          expect s!"outcome with {fuel}" (describe (runCaller loop fuel).outcome)
            "failed out of steps" }
  , { name := "a callee whose stack overflows ends the transaction"
      check := expect "outcome" (describe (runCaller grow 10000).outcome) "failed stack overflow" }
  , { name := "without limits the same callee runs out of steps"
      check := expect "outcome" (describe (runCaller grow 10000 .unbounded).outcome)
        "failed out of steps" } ]

/-- Counts the frames in slot 0, then calls itself. -/
def recurse : List Op :=
  [push0, .sload, lit 1, .add, push0, .sstore,
    push0, push0, push0, push0, push0, .address, .gas, .call, .stop]

def depthTests : List Test :=
  let w := worldOf [(1, recurse)]
  let r := execute 100000 {} (callOf w 1) w
  [ { name := "calls nest 1024 deep below the first frame, the next fails"
      check := do
        expect "outcome" (describe r.outcome) "returned []"
        expect "frames" (r.world.sload (BitVec.ofNat 160 1) 0).toNat 1025
        expect "fault" (toString Fault.callDepth) "call depth" } ]

def limitTests : List Test :=
  let run (ops : List Op) (limits : Limits) : String :=
    let w := worldOf [(1, ops)]
    describe (execute 100 {} (callOf w 1) w limits).outcome
  let store (offset : Nat) := [lit 1, lit offset, .mstore, .stop]
  [ { name := "the default limits are the machine's"
      check := do
        let w := worldOf [(1, store (1 <<< 24))]
        expect "default" (describe (execute 100 {} (callOf w 1) w).outcome)
          (describe (execute 100 {} (callOf w 1) w .machine).outcome)
        expect "machine" (describe (execute 100 {} (callOf w 1) w).outcome)
          "failed memory limit" }
  , { name := "a memory limit is a parameter"
      check := do
        expect "within" (run (store 32) { memory := some 64 }) "returned []"
        expect "beyond" (run (store 33) { memory := some 64 }) "failed memory limit"
        expect "none" (run (store 4096) .unbounded) "returned []" }
  , { name := "a stack limit is a parameter"
      check := do
        expect "within" (run [push0, push0, .stop] { stack := some 2 }) "returned []"
        expect "beyond" (run [push0, push0, push0, .stop] { stack := some 2 })
          "failed stack overflow"
        expect "none" (run [push0, push0, push0, .stop] .unbounded) "returned []" }
  , { name := "faults read as they did"
      check := expect "faults"
        ([Fault.outOfSteps, .memoryLimit, .stackOverflow, .stackUnderflow, .invalidJump,
          .invalidInstruction, .notModelled, .staticWrite, .staticValue,
          .returnDataBounds].map toString)
        ["out of steps", "memory limit", "stack overflow", "stack underflow", "invalid jump",
          "invalid instruction", "instruction not modelled", "state change in a static call",
          "value in a static call", "return data out of bounds"] } ]

/-- A test that `assemble` lays code out and `decodesBack` accepts it, so
`assembleChecked` returns the same bytes. -/
def decodes (name : String) (code : Array Instr) (size : Nat) : Test :=
  { name := s!"decodes back: {name}"
    check := do
      let bytes ← assemble code
      expect "size" bytes.size size
      expect "decodes back" (decodesBack code bytes) true
      let checked ← assembleChecked code
      expect "checked" checked.toList bytes.toList }

/-- Pushes of every width, 0 to 32 bytes. -/
def widths : Array Instr := (List.range 33).toArray.map fun w =>
  .op (Op.pushWord (BitVec.ofNat 256 (2 ^ (8 * w) - 1)))

/-- Every form of instruction. -/
def forms : Array Instr :=
  #[.op .stop, .label 1, .pushLabel 1, .pushEnd 3, .call 2 3 1 1, .label 3, .op .jumpdest,
    .label 2, .leave, .op .add, .op (.dup 3), .op (.swap 15), .op (.log 4)]

/-- A label past the first 256 bytes, which a push of two bytes names. -/
def far : Array Instr :=
  #[.pushLabel 9, .op .jump] ++ Array.replicate 12 (.op (lit (2 ^ 255))) ++
    #[.label 9, .pushEnd 0, .op .stop]

def decodeTests : List Test :=
  [ decodes "no code" #[] 0
  , decodes "pushes of every width" widths 561
  , decodes "every form" forms 19
  , decodes "a label two bytes wide" far 405
  , { name := "labels are pushed in one byte and in two"
      check := do
        let bytes ← assemble forms
        expect "push of label 1" (bytes.toList.take 4) [0x00, 0x5b, 0x60, 0x01]
        let bytes ← assemble far
        expect "push of label 9" (bytes.toList.take 3) [0x61, 0x01, 0x90] }
  , { name := "decodes back refuses changed bytes"
      check := do
        let bytes ← assemble far
        expect "a label moved" (decodesBack far (bytes.set! 2 0x00)) false
        expect "a byte more" (decodesBack far (bytes.push 0)) false
        expect "a byte less" (decodesBack far (bytes.extract 0 (bytes.size - 1))) false
        expect "other code" (decodesBack forms bytes) false } ]

def tests : List Test := callTests ++ depthTests ++ limitTests ++ decodeTests

#eval do
  let failed ← Tests.run tests
  if failed > 0 then throw (IO.userError s!"{failed} failed")

end Tests.Machine
