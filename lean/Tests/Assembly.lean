import Omegyu.Compile.Assembly
import Tests.Unit

/-!
# The assembly optimiser

Known answers for each family of rewrites of `Omegyu.Compile.Assembly`,
including the peephole rules on a block, the layout of
blocks, the shared ends of reverts, the shorter forms of wide literals and
the widths of pushes of labels and of the end, and code with procedures:
a body optimised, a return threaded, returns merged.  And code that must
stay as it is: a pattern split by a jump target, a push of the end that is
not folded, and code whose paths or stack are not known, among them a
procedure that takes more words than its call has.
-/

namespace Tests.Assembly

open Omegyu Omegyu.Evm Omegyu.Compile.Assembly

/-- The shortest push of a number. -/
def lit (n : Nat) : Op := Op.pushWord (BitVec.ofNat 256 n)

/-- A push two bytes wide. -/
def wide (n : Nat) : Op := .push 2 (BitVec.ofNat 256 n)

/-- A block's body and exit after the peephole pass, and the rules that
fired; the block is entered with at most `entry` words. -/
def peep (body : List Item) (exit : Exit) (entry : Option Nat := some 8) :
    List Item × Exit × List String :=
  let (b, fired) := rewrite (Rules.of rules) { entry } ⟨0, body.toArray, exit⟩
  (b.body.toList, b.exit, fired)

/-- An exit that keeps the stack: the instructions are inside the code. -/
def inside : Exit := .jump 1

/-- A conditional jump. -/
def branching : Exit := .branch 1 2

/-- A test that a rule rewrites a block of items to a known answer. -/
def rewritesItems (name rule : String) (body : List Item) (exit : Exit)
    (expected : List Item) (after : Exit := exit) (entry : Option Nat := some 8) : Test :=
  { name := s!"assembly: {name}"
    check := do
      let (ops, exit', fired) := peep body exit entry
      unless ops == expected && exit' == after do
        throw s!"got {reprStr ops} ending {reprStr exit'}"
      unless fired.contains rule do throw s!"{rule} did not fire, but {fired}" }

/-- A test that a rule rewrites a block of operations to a known answer. -/
def rewrites (name rule : String) (body : List Op) (exit : Exit) (expected : List Op)
    (after : Exit := exit) (entry : Option Nat := some 8) : Test :=
  rewritesItems name rule (body.map .op) exit (expected.map .op) after entry

/-- A test that the peephole pass leaves a block of items as it is. -/
def keepsItems (name : String) (body : List Item) (exit : Exit)
    (entry : Option Nat := some 8) : Test :=
  { name := s!"assembly: {name}"
    check := do
      let (ops, exit', fired) := peep body exit entry
      unless ops == body && exit' == exit do
        throw s!"rewritten to {reprStr ops} ending {reprStr exit'} by {fired}" }

/-- A test that the peephole pass leaves a block of operations as it is. -/
def keeps (name : String) (body : List Op) (exit : Exit) (entry : Option Nat := some 8) :
    Test :=
  keepsItems name (body.map .op) exit entry

/-- A test that the optimiser turns code into a known answer. -/
def optimises (name : String) (code expected : Array Instr) : Test :=
  { name := s!"assembly: {name}"
    check := do
      let out := optimise code
      unless out == expected do throw s!"got {reprStr out}" }

/-! ## Rules on values -/

def valueTests : List Test :=
  [ rewrites "a branch tests a word, not its double negation" "ISZERO ISZERO before a branch"
      [.caller, .iszero, .iszero] branching [.caller],
    keeps "a double negation that no branch tests stays" [.caller, .iszero, .iszero] inside,
    rewrites "a branch on a negated copy tests the word below the negation"
      "DUPk ISZERO DUP1 ISZERO before a branch"
      [.caller, .caller, .dup 1, .iszero, .dup 0, .iszero] branching
      [.caller, .caller, .dup 1, .iszero, .dup 2],
    keeps "a negated copy of the sixteenth word stays: DUP17 does not exist"
      [.dup 15, .iszero, .dup 0, .iszero] branching (entry := some 16),
    rewrites "three negations are one" "ISZERO ISZERO ISZERO"
      [.caller, .iszero, .iszero, .iszero] inside [.caller, .iszero],
    rewrites "a branch on inequality tests the difference" "EQ ISZERO before a branch"
      [.caller, .origin, .eq, .iszero] branching [.caller, .origin, .sub],
    keeps "a negated comparison before a branch stays" [.caller, .origin, .lt, .iszero] branching,
    -- The shorter window of `EQ ISZERO` is tried first and gives the same.
    rewrites "a branch on a word unequal to a literal tests the difference"
      "EQ ISZERO before a branch"
      [.caller, lit 0x11223344, .eq, .iszero] branching [.caller, lit 0x11223344, .sub],
    rewritesItems "a branch on a word unequal to the end of the code tests the difference"
      "EQ ISZERO before a branch"
      [.op .caller, .pushEnd 4, .op .eq, .op .iszero] branching
      [.op .caller, .pushEnd 4, .op .sub],
    rewrites "operands of an addition are not exchanged" "SWAP1 before a commutative operation"
      [.caller, .origin, .swap 0, .add] inside [.caller, .origin, .add],
    keeps "operands of a subtraction are exchanged" [.caller, .origin, .swap 0, .sub] inside,
    rewrites "exchanged operands of a comparison mirror it" "SWAP1 before a comparison"
      [.caller, .origin, .swap 0, .lt] inside [.caller, .origin, .gt],
    rewrites "a return of no data stops" "empty RETURN"
      [lit 0, lit 64] (.halt .return) [] (after := .halt .stop),
    keeps "a return of data stays" [lit 1, lit 0] (.halt .return),
    keeps "a revert of no data stays" [lit 0, lit 0] (.halt .revert),
    rewrites "an addition of literals is folded" "pure operation on literals"
      [lit 2, lit 3, .add] inside [lit 5],
    rewrites "a division by zero folds to zero" "pure operation on literals"
      [lit 0, lit 7, .div] inside [lit 0],
    rewrites "an addition to a two-byte literal is folded" "pure operation on literals"
      [wide 0x0102, lit 3, .add] inside [wide 0x0105],
    keepsItems "an addition to the end of the code is not folded"
      [.pushEnd 0, .op (lit 3), .op .add] inside,
    rewrites "adding zero is dropped" "literal that the operation ignores"
      [.caller, lit 0, .add] inside [.caller],
    keeps "subtracting zero from the top stays" [.caller, lit 0, .sub] inside,
    rewrites "a product with zero pops its operand" "PUSH 0 MUL"
      [.caller, lit 0, .mul] inside [.caller, .pop, lit 0],
    rewrites "an equality with zero is a test" "PUSH 0 EQ"
      [.caller, lit 0, .eq] inside [.caller, .iszero],
    rewrites "a copy exchanged with itself is the copy" "DUPk SWAPk"
      [.caller, .dup 0, .swap 0] inside [.caller, .dup 0],
    rewrites "a deep copy exchanged with itself" "DUPk SWAPk"
      [.dup 4, .swap 4] inside [.dup 4] ]

/-! ## Rules on the stack -/

def reused (name : String) (ops expected : Array Item) : Test :=
  { name := s!"assembly reuse: {name}", check := do
      let actual := (reuse ⟨0, ops, inside⟩).body
      unless actual == expected do throw s!"got {repr actual}, expected {repr expected}" }

def stackTests : List Test :=
  [ rewrites "a literal pushed and popped goes" "PUSH POP" [.caller, lit 5, .pop] inside [.caller],
    rewrites "a two-byte literal pushed and popped goes" "PUSH POP"
      [.caller, wide 0x1234, .pop] inside [.caller],
    rewritesItems "the end of the code pushed and popped goes" "PUSH POP"
      [.op .caller, .pushEnd 0, .op .pop] inside [.op .caller],
    rewrites "a copy popped goes" "DUPn POP" [.caller, .dup 0, .pop] inside [.caller],
    rewrites "an exchange undone goes" "SWAPn SWAPn"
      [.caller, .origin, .swap 0, .swap 0] inside [.caller, .origin],
    rewrites "a stored copy popped is the word stored" "DUP1 PUSH op POP"
      [.caller, .dup 0, lit 0x40, .mstore, .pop] inside [.caller, lit 0x40, .mstore],
    rewrites "a word stored and loaded back is copied" "PUSH c MSTORE PUSH c MLOAD"
      [.caller, lit 0x40, .mstore, lit 0x40, .mload] inside [.caller, .dup 0, lit 0x40, .mstore],
    keeps "a word stored and loaded back stays without room on the stack"
      [.caller, lit 0x40, .mstore, lit 0x40, .mload] inside (entry := none),
    keeps "a word stored and loaded back stays when the entry is at the limit"
      [.caller, lit 0x40, .mstore, lit 0x40, .mload] inside (entry := some 1023),
    rewrites "a sum popped pops its operands" "pure operation POP"
      [.caller, .origin, .add, .pop] inside [.caller, .origin, .pop, .pop],
    rewrites "two literals exchanged are pushed the other way" "independent words SWAP1"
      [lit 1, lit 2, .swap 0] inside [lit 2, lit 1],
    rewrites "copy from below a pushed literal" "independent words SWAP1"
      [.dup 1, lit 42, .swap 0] inside [lit 42, .dup 2],
    rewrites "copy moves before a push" "independent words SWAP1"
      [lit 42, .dup 3, .swap 0] inside [.dup 2, lit 42],
    rewrites "both copies move" "independent words SWAP1"
      [.dup 2, .dup 2, .swap 0] inside [.dup 1, .dup 3],
    keeps "no room for a deeper copy" [.dup 15, lit 42, .swap 0] inside (some 16),
    reused "a literal pushed twice" #[.op (lit 7), .op (lit 7)] #[.op (lit 7), .op (.dup 0)],
    reused "PUSH0 is cheaper than DUP1" #[.op (lit 0), .op (lit 0)] #[.op (lit 0), .op (lit 0)],
    reused "same code end" #[.pushEnd 3, .pushEnd 3] #[.pushEnd 3, .op (.dup 0)],
    reused "different code ends" #[.pushEnd 3, .pushEnd 4] #[.pushEnd 3, .pushEnd 4],
    reused "preserve known values through swap and a load"
      #[.pushEnd 4, .op .caller, .op (.swap 0), .op (.dup 1), .op .sload, .pushEnd 4]
      #[.pushEnd 4, .op .caller, .op (.swap 0), .op (.dup 1), .op .sload, .op (.dup 1)],
    reused "only DUP1 through DUP16 exist"
      (#[.pushEnd 2] ++ Array.replicate 16 (.op .caller) ++ #[.pushEnd 2])
      (#[.pushEnd 2] ++ Array.replicate 16 (.op .caller) ++ #[.pushEnd 2]),
    rewrites "each kept word of a run of SWAP1 POP moves once" "SWAP and POP run"
      [.swap 0, .pop, .swap 0, .pop, .swap 0, .pop] inside [.swap 2, .pop, .pop, .pop],
    rewrites "SWAP1 POP POP is POP POP" "SWAP and POP run" [.swap 0, .pop, .pop] inside
      [.pop, .pop],
    keeps "a run without a swap to spare stays" [.swap 1, .pop, .pop] inside,
    rewrites "an exchange before a halt that reads above it goes" "clean-up before a halt"
      [.swap 2, lit 32, lit 0] (.halt .return) [lit 32, lit 0],
    keeps "a load before a halt stays" [lit 0, .mload, lit 0, lit 0] (.halt .revert),
    keeps "a word the halt reads stays" [.pop, lit 0] (.halt .return) ]

/-! ## Layout -/

def p0 : Instr := .op (lit 0)

def layoutTests : List Test :=
  [ optimises "a jump to a jump goes where the second goes, and a jump to the next falls"
      #[.op .calldatasize, .pushLabel 1, .op .jumpi, .op .stop, .label 1, .pushLabel 2,
        .op .jump, .label 2, .op .caller, p0, .op .sstore, .op .stop]
      #[.op .calldatasize, .pushLabel 2, .op .jumpi, .op .stop, .label 2, .op .caller, p0,
        .op .sstore, .op .stop],
    optimises "code no path reaches goes"
      #[.pushLabel 1, .op .jump, .op .caller, .op .pop, .label 1, .op .stop] #[.op .stop],
    optimises "a branch on a literal is decided"
      #[.op (lit 1), .pushLabel 1, .op .jumpi, p0, p0, .op .revert, .label 1, .op .caller, p0,
        .op .sstore, .op .stop]
      #[.op .caller, p0, .op .sstore, .op .stop],
    optimises "a branch falls into the path that continues, its negation dropped"
      #[.op .callvalue, .op .iszero, .pushLabel 1, .op .jumpi, p0, p0, .op .revert, .label 1,
        .op .caller, p0, .op .sstore, .op .stop]
      #[.op .callvalue, .pushLabel 2, .op .jumpi, .op .caller, p0, .op .sstore, .op .stop,
        .label 2, p0, p0, .op .revert],
    optimises "a push and a pop split by a jump target stay"
      #[.op .caller, .op .caller, .op .calldatasize, .pushLabel 1, .op .jumpi, .op (lit 5),
        .label 1, .op .pop, p0, .op .sstore, .op .stop]
      #[.op .caller, .op .caller, .op .calldatasize, .pushLabel 2, .op .jumpi, .op (lit 5),
        .label 2, .op .pop, p0, .op .sstore, .op .stop],
    optimises "equal reverts merge"
      (errors 0x11223344 0x11223344)
      #[.op .calldatasize, .pushLabel 3, .op .jumpi, .op .callvalue, .pushLabel 3, .op .jumpi,
        .op .caller, p0, .op .sstore, .op .stop, .label 3, .op (lit 0x11223344), p0,
        .op .mstore, .op (lit 4), .op (lit 0x1c), .op .revert],
    optimises "reverts that end alike share their end"
      (errors 0x11223344 0x55667788)
      #[.op .calldatasize, .pushLabel 5, .op .jumpi, .op .callvalue, .pushLabel 3, .op .jumpi,
        .op .caller, p0, .op .sstore, .op .stop, .label 3, .op (lit 0x55667788), .label 4, p0,
        .op .mstore, .op (lit 4), .op (lit 0x1c), .op .revert, .label 5,
        .op (lit 0x11223344), .pushLabel 4, .op .jump],
    optimises "a wide literal takes a shorter form"
      #[.op (lit (0xa9059cbb * 2 ^ 224)), p0, .op .mstore, .op .stop]
      #[.op (lit 0xa9059cbb), .op (lit 0xe0), .op .shl, p0, .op .mstore, .op .stop],
    optimises "a literal whose shorter form saves a byte for six gas stays"
      #[.op (lit (2 ^ 32)), p0, .op .sstore, .op .stop]
      #[.op (lit (2 ^ 32)), p0, .op .sstore, .op .stop],
    optimises "reverts that push the same end of the code merge"
      (ended 5 5)
      #[.op .calldatasize, .pushLabel 3, .op .jumpi, .op .callvalue, .pushLabel 3, .op .jumpi,
        .op .caller, p0, .op .sstore, .op .stop, .label 3, .pushEnd 5, p0, .op .mstore,
        .op (lit 32), p0, .op .revert],
    optimises "reverts that push different ends of the code only share what follows"
      (ended 5 6)
      #[.op .calldatasize, .pushLabel 5, .op .jumpi, .op .callvalue, .pushLabel 3, .op .jumpi,
        .op .caller, p0, .op .sstore, .op .stop, .label 3, .pushEnd 6, .label 4, p0,
        .op .mstore, .op (lit 32), p0, .op .revert, .label 5, .pushEnd 5, .pushLabel 4,
        .op .jump],
    optimises "code that may take a word the stack does not hold stays"
      #[.op .pop, .op .stop] #[.op .pop, .op .stop],
    optimises "code that jumps where it computes stays"
      #[.op .caller, .op .jump] #[.op .caller, .op .jump],
    optimises "code that pushes a label for anything but a jump stays"
      #[.pushLabel 1, .op .pop, .label 1, .op .stop]
      #[.pushLabel 1, .op .pop, .label 1, .op .stop] ]
where
  /-- Two errors after branches, each a selector stored and reverted with. -/
  errors (a b : Nat) : Array Instr :=
    let error (selector : Nat) : Array Instr :=
      #[.op (lit selector), p0, .op .mstore, .op (lit 4), .op (lit 0x1c), .op .revert]
    #[.op .calldatasize, .pushLabel 1, .op .jumpi, .op .callvalue, .pushLabel 2, .op .jumpi,
      .op .caller, p0, .op .sstore, .op .stop, .label 1] ++ error a ++ #[.label 2] ++ error b
  /-- Two reverts after branches, each with the end of the code plus some
  bytes stored. -/
  ended (a b : Nat) : Array Instr :=
    let error (extra : Nat) : Array Instr :=
      #[.pushEnd extra, p0, .op .mstore, .op (lit 32), p0, .op .revert]
    #[.op .calldatasize, .pushLabel 1, .op .jumpi, .op .callvalue, .pushLabel 2, .op .jumpi,
      .op .caller, p0, .op .sstore, .op .stop, .label 1] ++ error a ++ #[.label 2] ++ error b

/-! ## Widths of pushes -/

/-- A test that assembly gives known bytes. -/
def assembles (name : String) (code : Array Instr) (expected : List UInt8) : Test :=
  { name := s!"assembly: {name}"
    check := do
      let bytes ← assemble code
      expect "the bytes" bytes.toList expected }

def widthTests : List Test :=
  [ assembles "a label below 256 is pushed in one byte"
      #[.pushLabel 1, .op .jump, .label 1, .op .stop] [0x60, 0x03, 0x56, 0x5b, 0x00],
    assembles "a label at zero is pushed by PUSH0" #[.label 0, .pushLabel 0, .op .jump]
      [0x5b, 0x5f, 0x56],
    { name := "assembly: a label past 255 is pushed in two bytes"
      check := do
        let bytes ← assemble (#[.pushLabel 1, .op .jump] ++ Array.replicate 300 (.op .caller) ++
          #[.label 1, .op .stop])
        expect "the push" (bytes.toList.take 3) [0x61, 0x01, 0x30] },
    { name := "assembly: pushes narrow until every label's position fits them"
      check := do
        let jumps := (List.replicate 60 [Instr.pushLabel 1, .op .jump]).flatten.toArray
        let filler := Array.replicate 100 (Instr.op .caller)
        let bytes ← assemble (jumps ++ #[.label 1] ++ filler ++ #[.pushLabel 2, .op .jump] ++
          filler ++ #[.label 2, .op .stop])
        expect "the first push" (bytes.toList.take 2) [0x60, 0xb4]
        expect "the size" bytes.size 387
        expect "the push past 255" (bytes.toList.drop 281 |>.take 3) [0x61, 0x01, 0x81] },
    assembles "the end of short code is pushed in one byte" #[.pushEnd 0, .op .pop, .op .stop]
      [0x60, 0x04, 0x50, 0x00],
    assembles "the end of the code plus some bytes is pushed" #[.pushEnd 10, .op .stop]
      [0x60, 0x0d, 0x00],
    { name := "assembly: the end at 255 is pushed in one byte"
      check := do
        let bytes ← assemble (#[.pushEnd 0] ++ Array.replicate 252 (.op .caller) ++ #[.op .stop])
        expect "the push" (bytes.toList.take 2) [0x60, 0xff]
        expect "the size" bytes.size 255 },
    { name := "assembly: the end past 255 is pushed in two bytes"
      check := do
        let bytes ← assemble (#[.pushEnd 0] ++ Array.replicate 253 (.op .caller) ++ #[.op .stop])
        expect "the push" (bytes.toList.take 3) [0x61, 0x01, 0x01]
        expect "the size" bytes.size 257 },
    { name := "assembly: the bytes after the end widen its push"
      check := do
        let bytes ← assemble (#[.pushEnd 1] ++ Array.replicate 252 (.op .caller) ++ #[.op .stop])
        expect "the push" (bytes.toList.take 3) [0x61, 0x01, 0x01]
        expect "the size" bytes.size 256 },
    { name := "assembly: a label defined twice is an error"
      check := match assemble #[.label 1, .label 1] with
        | .ok _ => throw "assembled"
        | .error _ => pure () },
    { name := "assembly: a label pushed but not defined is an error"
      check := match assemble #[.pushLabel 1, .op .jump] with
        | .ok _ => throw "assembled"
        | .error _ => pure () } ]

/-! ## Procedures -/

/-- A procedure that takes a word and leaves its negation: where it returns
is on top, the word under it. -/
def negation : Array Instr := #[.op (.swap 0), .op .iszero, .op (.swap 0), .leave]

def procedureTests : List Test :=
  [ assembles "a call pushes where it returns and its entry, and jumps; a return jumps"
      #[.call 1 2 0 0, .label 2, .op .stop, .label 1, .leave]
      [0x60, 0x05, 0x60, 0x07, 0x56, 0x5b, 0x00, 0x5b, 0x56],
    optimises "a procedure's body is optimised as any code"
      (#[.op .caller, .call 1 2 1 1, .label 2, p0, .op .sstore, .op .stop, .label 1, p0,
        .op .pop] ++ negation)
      (#[.op .caller, .call 2 1 1 1, .label 1, p0, .op .sstore, .op .stop, .label 2] ++
        negation),
    optimises "a call returns where the block it returned to jumps"
      (#[.op .caller, .call 1 2 1 1, .label 2, .pushLabel 3, .op .jump, .label 3, p0,
        .op .sstore, .op .stop, .label 1] ++ negation)
      (#[.op .caller, .call 2 1 1 1, .label 1, p0, .op .sstore, .op .stop, .label 2] ++
        negation),
    optimises "two calls whose returns are alike return to one block"
      (#[.op .calldatasize, .pushLabel 3, .op .jumpi, .op .caller, .call 1 2 1 1, .label 2,
        p0, .op .sstore, .op .stop, .label 3, .op .origin, .call 1 4 1 1, .label 4, p0,
        .op .sstore, .op .stop, .label 1] ++ negation)
      (#[.op .calldatasize, .pushLabel 4, .op .jumpi, .op .caller, .call 3 2 1 1, .label 2,
        p0, .op .sstore, .op .stop, .label 3] ++ negation ++
        #[.label 4, .op .origin, .call 3 2 1 1]),
    optimises "a procedure that takes a word the call does not have stays"
      #[.call 1 2 1 0, .label 2, .op .stop, .label 1, .op (.swap 0), .op .pop, .leave]
      #[.call 1 2 1 0, .label 2, .op .stop, .label 1, .op (.swap 0), .op .pop, .leave] ]

def tests : List Test := valueTests ++ stackTests ++ layoutTests ++ widthTests ++ procedureTests

end Tests.Assembly
