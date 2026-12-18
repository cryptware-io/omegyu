import Examples
import Omegyu.Compile.Assembly.Check
import Omegyu.Compile.Contract
import Omegyu.Std.Finance.Lending
import Omegyu.Std.Finance.AMM
import Tests.Interop
import Tests.Stored
import Tests.Sum
import Tests.Topics
import Tests.Unit
import Tests.Vault.Unlocked

/-!
# Checking the optimised assembly

Known answers of `Omegyu.Compile.Assembly.Check`: what the optimiser makes
of small programs, one family of rewrites each, is checked against them;
code changed wrongly is refused, each kind of mistake for its own reason;
and the optimiser's code for each example contract, runtime and creation,
is checked against the emitter's.
-/

namespace Tests.AssemblyCheck

open Omegyu Omegyu.Evm Omegyu.Compile Omegyu.Compile.Assembly

/-- The shortest push of a number. -/
def lit (n : Nat) : Instr := .op (Op.pushWord (BitVec.ofNat 256 n))

/-- `PUSH0`. -/
def p0 : Instr := lit 0

/-- Why the check refuses code, or nothing. -/
def verdict (code improved : Array Instr) : Except String Unit := do
  let found ← Check.relate code improved
  unless found.has 0 0 && Check.closed (.of code) (.of improved) found do
    throw "the pairs found are not closed"
  unless Check.check code improved do throw "refused"

/-- A test that the check relates code changed by hand to the original. -/
def accepts (name : String) (code improved : Array Instr) : Test :=
  { name := s!"assembly check: {name}", check := verdict code improved }

/-- A test that the optimiser changes code and the check accepts it. -/
def optimised (name : String) (code : Array Instr) : Test :=
  { name := s!"assembly check: {name}"
    check := do
      let out := optimise code
      if out == code then throw "the optimiser left the code as it was"
      verdict code out
      unless optimiseChecked code == out do throw "optimiseChecked differs from optimise" }

/-- A test that the check refuses code, for a reason that mentions `why`. -/
def refuses (name why : String) (code improved : Array Instr) : Test :=
  { name := s!"assembly check: {name}"
    check := do
      if Check.check code improved then throw "accepted"
      match verdict code improved with
      | .ok () => throw "relate found closed pairs"
      | .error message =>
        unless (message.splitOn why).length > 1 do throw s!"refused for: {message}" }

/-! ## What the optimiser does -/

/-- A procedure that takes a word and leaves its negation: where it returns
is on top, the word under it. -/
def negation : Array Instr := #[.op (.swap 0), .op .iszero, .op (.swap 0), .leave]

/-- Two errors after branches, each a selector stored and reverted with. -/
def errors (a b : Nat) : Array Instr :=
  let error (selector : Nat) : Array Instr :=
    #[lit selector, p0, .op .mstore, lit 4, lit 0x1c, .op .revert]
  #[.op .calldatasize, .pushLabel 1, .op .jumpi, .op .callvalue, .pushLabel 2, .op .jumpi,
    .op .caller, p0, .op .sstore, .op .stop, .label 1] ++ error a ++ #[.label 2] ++ error b

/-- Sharing a namespace word has to preserve both the effect and the depth
read by the time it happens, including on short initial stacks. -/
def nearbyTests : List Test :=
  let base := 0x91a55cc71e4253565761932c154484c21a4d96493e3695c871f98fc92803493f
  let moving := #[lit base, .op .sload, lit (base + 1), .op .sstore, .op .stop]
  let shared (delta : Nat) := #[lit base, .op (.dup 0), .op .sload, .op (.swap 0),
    lit delta, .op .add, .op .sstore, .op .stop]
  [ optimised "share increasing slots over a load" moving,
    optimised "share decreasing slots across a store"
      #[.op .caller, .op .origin, lit (base + 3), .op .sstore, lit base, .op .sstore, .op .stop],
    accepts "recover a saved slot under a loaded value" moving (shared 1),
    refuses "a wrong difference between slots" "effect" moving (shared 2),
    { name := "assembly check: a saved slot needs headroom"
      check := do
        let some blocks := cut moving | throw "no block"
        let b := blocks[0]!
        let applyAt (h : Nat) := (rewrite (Rules.of [Rule.nearby]) { entry := some h } b).1
        if applyAt 1021 == b || applyAt 1022 != b then throw "wrong peak" },
    { name := "assembly check: cannot read under the first effect"
      check := do
        let some blocks := cut #[lit base, .op .sload, .op .add, lit (base + 1), .op .sstore,
          .op .stop] | throw "no block"
        let b := blocks[0]!
        let (_, fired) := rewrite (Rules.of [Rule.nearby]) { entry := some 1 } b
        unless fired.isEmpty do throw "reached below a load" } ]

def optimiserTests : List Test :=
  [ optimised "operations on literals fold, a pushed word popped goes"
      #[lit 2, lit 3, .op .add, lit 7, .op .pop, p0, .op .sstore, .op .stop],
    optimised "commuted and mirrored operands, an ignored literal, a test of zero"
      #[.op .caller, .op .origin, .op (.swap 0), .op .add, .op .caller, .op .origin,
        .op (.swap 0), .op .lt, .op .add, p0, .op .add, p0, .op .eq, p0, .op .sstore,
        .op .stop],
    optimised "a word stored and loaded back is the word"
      #[.op .caller, lit 0x40, .op .mstore, lit 0x40, .op .mload, p0, .op .sstore, .op .stop],
    optimised "a return of no data stops"
      #[.op .caller, p0, .op .sstore, p0, lit 0x40, .op .return],
    optimised "a double negation before a branch goes, and the branch falls the other way"
      #[.op .callvalue, .op .iszero, .op .iszero, .pushLabel 1, .op .jumpi, .op .caller, p0,
        .op .sstore, .op .stop, .label 1, p0, p0, .op .revert],
    optimised "a branch on a literal is a jump"
      #[lit 1, .pushLabel 1, .op .jumpi, p0, p0, .op .revert, .label 1, .op .caller, p0,
        .op .sstore, .op .stop],
    optimised "a jump to a block that jumps goes where it leads"
      #[.op .calldatasize, .pushLabel 1, .op .jumpi, .op .caller, p0, .op .sstore,
        .pushLabel 2, .op .jump, .label 1, .pushLabel 2, .op .jump, .label 2, .op .origin, p0,
        .op .sstore, .op .stop],
    optimised "equal reverts merge" (errors 0x11223344 0x11223344),
    optimised "reverts that end alike share their end" (errors 0x11223344 0x55667788),
    optimised "a wide literal takes a shorter form"
      #[lit (0xa9059cbb * 2 ^ 224), p0, .op .mstore, .op .stop],
    optimised "a procedure's body is optimised as any code"
      (#[.op .caller, .call 1 2 1 1, .label 2, p0, .op .sstore, .op .stop, .label 1, p0,
        .op .pop] ++ negation),
    optimised "two calls whose returns are alike return to one block"
      (#[.op .calldatasize, .pushLabel 3, .op .jumpi, .op .caller, .call 1 2 1 1, .label 2,
        p0, .op .sstore, .op .stop, .label 3, .op .origin, .call 1 4 1 1, .label 4, p0,
        .op .sstore, .op .stop, .label 1] ++ negation) ]

/-! ## Code changed by hand -/

/-- A branch on the first word of the call data to a store of 2, past a
store of 1. -/
def branching : Array Instr :=
  #[p0, .op .calldataload, .pushLabel 1, .op .jumpi, lit 1, p0, .op .sstore, .op .stop,
    .label 1, lit 2, p0, .op .sstore, .op .stop]

/-- A procedure that drops the word under where it returns. -/
def dropping (body : Array Instr) : Array Instr :=
  #[lit 7, .call 1 2 1 0, .label 2, .op .stop, .label 1] ++ body

/-- Two words of the call data, `a` on top of `b`. -/
def operands : Array Instr := #[lit 32, .op .calldataload, p0, .op .calldataload]

/-- A jump to a call site and the call itself both push a label. Only the
call leaves a return address on the stack when control transfers. -/
def callTests : List Test :=
  let call (offset : Nat) (resume : Op) : Array Instr :=
    #[.call 2 3 0 0, .label 3, .op resume, .label 2, lit offset, .op .mload, .op .pop, .leave]
  let direct := call 160 .stop
  let viaJump := #[.pushLabel 1, .op .jump, .label 1] ++ direct
  let viaBranch := #[lit 1, .pushLabel 1, .op .jumpi, .op .invalid, .label 1, lit 1] ++ direct
  [ accepts "a jump to a call site is related to itself" viaJump viaJump,
    accepts "remove a jump to a call site" viaJump direct,
    accepts "fold a branch to a call site" viaBranch (#[lit 1] ++ direct),
    refuses "a changed load in the callee" "effect" viaJump (call 192 .stop),
    refuses "a changed halt after the call" "halts differ" viaJump (call 160 .invalid) ]

def handTests : List Test :=
  [ refuses "a self-loop cannot replace STOP" "without progress"
      #[.op .stop] #[.label 0, .pushLabel 0, .op .jump],
    refuses "two jumps cannot replace STOP with a cycle" "without progress"
      #[.op .stop] #[.label 0, .pushLabel 1, .op .jump, .label 1, .pushLabel 0, .op .jump],
    accepts "a finite chain of jumps can reach STOP"
      #[.op .stop]
      #[.pushLabel 1, .op .jump, .label 0, .op .stop, .label 1, .pushLabel 0, .op .jump],
    accepts "invert a folded condition and exchange both successors"
      #[p0, .pushLabel 1, .op .jumpi, .op .stop, .label 1, p0, p0, .op .revert]
      #[lit 1, .pushLabel 1, .op .jumpi, p0, p0, .op .revert, .label 1, .op .stop],
    accepts "match a constant branch before proceeding to a second condition"
      #[p0, .pushLabel 1, .op .jump, .label 1, p0, .op .eq, .pushLabel 2, .op .jumpi,
        .op .stop, .label 2, .op .callvalue, .pushLabel 3, .op .jumpi, .op .stop,
        .label 3, .op .invalid]
      #[lit 1, .pushLabel 2, .op .jumpi, .op .stop, .label 2, .op .callvalue,
        .pushLabel 3, .op .jumpi, .op .stop, .label 3, .op .invalid],
    refuses "a constant branch in the opposite direction" "halts differ"
      #[p0, .pushLabel 1, .op .jumpi, .op .stop, .label 1, .op .invalid]
      #[lit 1, .pushLabel 1, .op .jumpi, .op .stop, .label 1, .op .invalid],
    accepts "code is related to itself" branching branching,
    accepts "a branch on the negation falls the other way"
      branching
      #[p0, .op .calldataload, .op .iszero, .pushLabel 5, .op .jumpi, lit 2, p0, .op .sstore,
        .op .stop, .label 5, lit 1, p0, .op .sstore, .op .stop],
    accepts "an equality tested falls where the difference jumps"
      (operands ++ #[.op .eq, .pushLabel 1, .op .jumpi, lit 1, p0, .op .sstore, .op .stop,
        .label 1, lit 2, p0, .op .sstore, .op .stop])
      (operands ++ #[.op .sub, .pushLabel 1, .op .jumpi, lit 2, p0, .op .sstore, .op .stop,
        .label 1, lit 1, p0, .op .sstore, .op .stop]),
    accepts "a procedure that drops the word with a swap and a pop"
      (dropping #[.op (.swap 0), .op .pop, .leave])
      (dropping #[.op (.swap 0), .op .pop, .leave]),
    accepts "labels renamed"
      branching
      #[p0, .op .calldataload, .pushLabel 9, .op .jumpi, lit 1, p0, .op .sstore, .op .stop,
        .label 9, lit 2, p0, .op .sstore, .op .stop],
    refuses "a dropped store" "effect" #[lit 1, p0, .op .sstore, .op .stop] #[.op .stop],
    refuses "exchanged operands of a subtraction" "effect"
      (operands ++ #[.op .sub, p0, .op .sstore, .op .stop])
      (operands ++ #[.op (.swap 0), .op .sub, p0, .op .sstore, .op .stop]),
    accepts "exchanged operands of an addition"
      (operands ++ #[.op .add, p0, .op .sstore, .op .stop])
      (operands ++ #[.op (.swap 0), .op .add, p0, .op .sstore, .op .stop]),
    refuses "a jump retargeted" "effect"
      #[.pushLabel 1, .op .jump, .label 2, lit 2, p0, .op .sstore, .op .stop, .label 1, lit 1,
        p0, .op .sstore, .op .stop]
      #[.pushLabel 2, .op .jump, .label 2, lit 2, p0, .op .sstore, .op .stop, .label 1, lit 1,
        p0, .op .sstore, .op .stop],
    refuses "two effects exchanged" "effect"
      #[lit 1, p0, .op .sstore, lit 2, lit 1, .op .sstore, .op .stop]
      #[lit 2, lit 1, .op .sstore, lit 1, p0, .op .sstore, .op .stop],
    refuses "a wrong fold" "effect"
      #[lit 2, lit 3, .op .add, p0, .op .sstore, .op .stop] #[lit 6, p0, .op .sstore, .op .stop],
    accepts "a right fold"
      #[lit 2, lit 3, .op .add, p0, .op .sstore, .op .stop] #[lit 5, p0, .op .sstore, .op .stop],
    refuses "a branch with its targets exchanged" "effect"
      branching
      #[p0, .op .calldataload, .pushLabel 1, .op .jumpi, lit 2, p0, .op .sstore, .op .stop,
        .label 1, lit 1, p0, .op .sstore, .op .stop],
    refuses "a condition negated without exchanging the targets" "effect"
      branching
      #[p0, .op .calldataload, .op .iszero, .pushLabel 1, .op .jumpi, lit 1, p0, .op .sstore,
        .op .stop, .label 1, lit 2, p0, .op .sstore, .op .stop],
    refuses "a branch on another condition" "conditions differ"
      branching
      #[p0, .op .calldataload, lit 1, .op .add, .pushLabel 1, .op .jumpi, lit 1, p0,
        .op .sstore, .op .stop, .label 1, lit 2, p0, .op .sstore, .op .stop],
    refuses "a deeper read of the stack" "deeper"
      (dropping #[.op (.swap 0), .op .pop, .leave])
      (dropping #[.op (.dup 2), .op .pop, .op (.swap 0), .op .pop, .leave]),
    refuses "a word of the stack used before the original uses it" "as a word"
      (dropping #[.op (.swap 0), .op .pop, .leave])
      (dropping #[.op (.dup 0), p0, .op .add, .op .pop, .op (.swap 0), .op .pop, .leave]),
    refuses "a return to another word of the stack" "different values"
      (dropping #[.op (.swap 0), .op .pop, .leave])
      (dropping #[.op (.swap 0), .leave]),
    accepts "a jump through a word loaded from memory"
      #[lit 7, lit 0x80, .op .mload, .op (.swap 0), .op .pop, .op .jump]
      #[lit 0x80, .op .mload, .op .jump],
    refuses "a jump through another word loaded from memory" "different values"
      #[lit 0x80, .op .mload, lit 0xa0, .op .mload, .op .pop, .op .jump]
      #[lit 0x80, .op .mload, lit 0xa0, .op .mload, .op (.swap 0), .op .pop, .op .jump],
    refuses "a jump through memory over another stack" "stacks differ"
      #[lit 1, lit 0x80, .op .mload, .op .jump]
      #[lit 2, lit 0x80, .op .mload, .op .jump],
    refuses "a label added to" "label as a word"
      #[.pushLabel 1, .op .jump, .label 1, .op .stop]
      #[.pushLabel 1, p0, .op .add, .op .jump, .label 1, .op .stop],
    refuses "a return of data for a stop" "halts differ"
      #[lit 32, p0, .op .return] #[.op .stop],
    accepts "a return of no data for a stop" #[p0, lit 64, .op .return] #[.op .stop],
    refuses "a load forwarded past another effect" "effect"
      #[.op .caller, lit 0x40, .op .mstore, lit 1, p0, .op .sstore, lit 0x40, .op .mload, p0,
        .op .sstore, .op .stop]
      #[.op .caller, .op (.dup 0), lit 0x40, .op .mstore, lit 1, p0, .op .sstore, p0,
        .op .sstore, .op .stop],
    refuses "code that runs past its end" "past the end"
      #[.op .caller, .op .stop] #[.op .caller],
    refuses "a jump to a label not defined" "undefined"
      #[.pushLabel 1, .op .jump, .label 1, .op .stop]
      #[.pushLabel 2, .op .jump, .label 1, .op .stop] ]

/-! ## The examples -/

/-- The contracts whose code is checked: the examples, as `Artifacts.lean`
lists them, and the contracts of the tests. -/
def contracts : List (String × Contract) :=
  [ ("Lending", Omegyu.Std.Lending.contract.toContract), ("Pool", Omegyu.Std.AMM.contract.toContract),
    ("Token", Omegyu.Std.Token.contract), ("ManagedToken", Examples.ManagedToken.contract.toContract),
    ("Vault", Omegyu.Std.Vault.contract.toContract), ("VaultOpen", Tests.Vault.unlocked),
    ("TokenReader", Examples.TokenReader.contract.toContract),
    ("Wrapped", Examples.Wrapped.contract), ("Guestbook", Tests.Interop.guestbook),
    ("Sums", Tests.Sum.contract), ("Stored", Tests.Stored.contract),
    ("Books", Tests.Stored.books), ("Topics", Tests.Topics.contract) ]

/-- The emitter's assembly of a contract's runtime and creation code. -/
def emittedCode (c : Contract) : Except String (Array Instr × Array Instr) := do
  let slots := slots c
  let (program, scratch) ← lowered slots (runtime c)
  let runtimeCode ← Emit.emitted program scratch
  let deployed ← assembled runtimeCode
  let (program, scratch) ← lowered slots (creation c deployed.size)
  return (runtimeCode, ← Emit.emitted program scratch deployed.size)

def exampleTests : List Test :=
  contracts.map fun (name, c) =>
    { name := s!"assembly check: the optimised code of {name} is checked"
      check := do
        let (runtimeCode, creationCode) ← emittedCode c
        for (part, code) in [("runtime", runtimeCode), ("creation", creationCode)] do
          (verdict code (optimise code)).mapError (s!"{part}: " ++ ·)
          unless optimiseChecked code == optimise code do
            throw s!"{part}: optimiseChecked differs from optimise" }

def tests : List Test := nearbyTests ++ optimiserTests ++ callTests ++ handTests ++ exampleTests

end Tests.AssemblyCheck
