import Examples
import Omegyu.Compile.Contract
import Omegyu.Compile.Emit.Check
import Tests.Flow
import Tests.Interop
import Tests.Stored
import Tests.Sum
import Tests.Topics
import Tests.Unit
import Tests.Vault.Unlocked

/-!
# Checking emitted code

Known answers of `Omegyu.Compile.Emit.Check`: the emitter's code for small
programs, together covering every kind of node of the intermediate code, is
checked and accepted; code changed by hand is refused, each kind of mistake
for its own reason; and the code of each example contract, runtime and
creation, shared and not, is accepted and is the code `emitted` returns.
-/

namespace Tests.EmitCheck

open Omegyu Omegyu.Evm Omegyu.Compile Omegyu.Ir

/-- A word. -/
def w (n : Nat) : Expr := .lit (BitVec.ofNat 256 n)

/-- The word of call data at an offset. -/
def cd (n : Nat) : Expr := .input .calldata (w n)

def x (v : Var) : Expr := .var v

/-- The shortest push of a number. -/
def lit (n : Nat) : Instr := .op (Op.pushWord (BitVec.ofNat 256 n))

/-- The memory the programs below leave to the emitter from. -/
def scratch : Nat := 64

/-- Why the check refuses the emitter's code for a program, or nothing; and
that `emittedChecked` returns what `emitted` does. -/
def verdict (program : Code) (scratch size : Nat) : Except String Unit := do
  let (code, _) ← Emit.emittedChecked program scratch size
  unless code == (← Emit.emitted program scratch size) do
    throw "emittedChecked differs from emitted"

/-- A test that the emitter's code for a program is accepted. -/
def accepts (name : String) (program : Code) (size : Nat := 0) : Test :=
  { name := s!"emit check: {name}", check := verdict program scratch size }

/-- A test that the check refuses code for a reason that mentions `why`. -/
def refusesCode (name why : String) (program : Code) (code : Array Instr)
    (cert : Emit.Check.Certificate) : Test :=
  { name := s!"emit check: refuses {name}"
    check := do
      if Emit.Check.check program code cert then throw "accepted"
      match Emit.Check.verdict program code cert with
      | .ok () => throw "the verdict accepts"
      | .error message =>
        unless (message.splitOn why).length > 1 do throw s!"refused for: {message}" }

/-- A test that the check refuses the emitter's code for a program changed
by `mutate`, for a reason that mentions `why`. -/
def refuses (name why : String) (program : Code) (mutate : Array Instr → Array Instr)
    (size : Nat := 0) : Test :=
  { name := s!"emit check: refuses {name}"
    check := do
      let (code, cert) ← Emit.emittedChecked program scratch size
      let wrong := mutate code
      if wrong == code then throw "the mutation changed nothing"
      (refusesCode name why program wrong cert).check }

/-! ## Mutations -/

/-- The first position of the code that `p` holds of. -/
def position (code : Array Instr) (p : Nat → Bool) : Option Nat := (List.range code.size).find? p

/-- The position of the first instruction that `p` holds of. -/
def find (code : Array Instr) (p : Instr → Bool) : Option Nat := position code fun i => p code[i]!

/-- The position of the first instruction that `p` holds of and `next`
follows. -/
def findBefore (code : Array Instr) (p : Instr → Bool) (next : Instr) : Option Nat :=
  position code fun i => p code[i]! && code[i + 1]? == some next

/-- The code without the first instruction `p` holds of. -/
def drop (p : Instr → Bool) (code : Array Instr) : Array Instr :=
  match find code p with
  | some i => code.eraseIdx! i
  | none => code

/-- The code with `i` before the first instruction `p` holds of. -/
def insertBefore (p : Instr → Bool) (i : Instr) (code : Array Instr) : Array Instr :=
  match find code p with
  | some at' => code.insertIdx! at' i
  | none => code

/-- The code with the first instruction `p` holds of replaced by `f` of it. -/
def replace (p : Instr → Bool) (f : Instr → Instr) (code : Array Instr) : Array Instr :=
  match find code p with
  | some i => code.set! i (f code[i]!)
  | none => code

/-- The code with `i` before the first jump to `l`. -/
def beforeJump (l : Label) (i : Instr) (code : Array Instr) : Array Instr :=
  match findBefore code (· == .pushLabel l) (.op .jump) with
  | some at' => code.insertIdx! at' i
  | none => code

/-- The code with the first branch's condition negated. -/
def negateBranch (code : Array Instr) : Array Instr :=
  match find code (· == .op .jumpi) with
  | some (i + 1) => code.insertIdx! i (.op .iszero)
  | _ => code

def pushes (v : Nat) : Instr → Bool
  | .op (.push _ u) => u.toNat == v
  | _ => false

/-! ## Programs -/

/-- Loads, stores, copies, hashes, logs and account reads. -/
def effects : Code :=
  .sload 1 .persistent (cd 0) <|
  .sload 2 .transient (cd 32) <|
  .sstore .persistent (x 1) (x 2) <|
  .sstore .transient (x 2) (.bin .sub (x 1) (x 2)) <|
  .mstore (w 0) (x 1) <|
  .mstore8 (w 1) (x 2) <|
  .mload 3 (w 0) <|
  .mcopy (w 32) (w 0) (w 32) <|
  .calldatacopy (w 0) (w 4) (.env .calldatasize) <|
  .codecopy (w 0) (w 0) (w 32) <|
  .keccak 4 (w 0) (w 64) <|
  .log [] (w 0) (w 32) <|
  .log [x 3] (w 0) (w 32) <|
  .log [x 3, x 4, x 1, x 2] (w 0) (w 32) <|
  .extcodesize 5 (x 4) <|
  .balance 6 (.env .address) <|
  .balance 7 (x 5) <|
  .ret (w 0) (.bin .add (x 6) (x 7))

/-- Every operation and fact of the call, stored. -/
def arithmetic : Code :=
  let ops : List Op2 :=
    [.add, .sub, .mul, .div, .mod, .exp, .sdiv, .smod, .slt, .sgt, .sar, .signextend, .lt, .gt,
      .eq, .and, .or, .xor, .shl, .shr, .byte]
  let envs : List Ir.Env :=
    [.address, .caller, .origin, .callvalue, .calldatasize, .timestamp, .number, .chainid,
      .coinbase, .prevrandao, .gaslimit, .basefee, .blobbasefee, .gasprice, .codesize]
  let stores :=
    ops.map (fun o => Expr.bin o (x 1) (x 2)) ++ envs.map .env ++
      [.input .blockHash (x 1), .input .blobHash (x 2),
        .un .iszero (x 1), .un .not (x 2), .tern .addmod (x 1) (x 2) (cd 64),
        .tern .mulmod (x 2) (x 1) (cd 64), .bin .exp (w 3) (w 5)]
  .let_ 1 (cd 0) <| .let_ 2 (cd 32) <|
  stores.zipIdx.foldr (fun (e, i) k => .let_ (i + 3) e (.sstore .persistent (w i) (x (i + 3)) k))
    .stop

/-- Calls, static and not, what they returned, and a revert with it. -/
def calls : Code :=
  .call 1 ⟨.ordinary, .withStipend 20_000⟩ (cd 0) (.env .callvalue) (w 0) (w 32) (w 0) (w 32) <|
  .branch (.un .iszero (x 1)) .bubble <|
  .returndatasize 2 <|
  .returndatacopy (w 0) (w 0) (x 2) <|
  .call 3 ⟨.static, .request 0⟩ (cd 32) (w 0) (w 0) (w 0) (w 0) (w 0) <|
  .sstore .persistent (w 0) (x 3) <|
  .call 4 ⟨.delegate, .request 50_000⟩ (cd 64) (w 0) (w 0) (x 2) (w 0) (w 32) <|
  .branch (x 4) (.ret (w 0) (x 2)) .bubble

/-- Pass the first address as endowment to a salted creation. -/
def creations : Code :=
  .create 1 (cd 0) (w 7) (w 11) none <|
  .create 2 (x 1) (w 13) (w 17) (some (cd 32)) <|
  .mstore (w 0) (x 2) <| .ret (w 0) (w 32)

/-- Allocations of words and of a size the call gives. -/
def allocation : Code :=
  .alloc 1 (w 64) <|
  .alloc 2 (cd 0) <|
  .alloc 3 (w 32) <|
  .mstore (x 1) (x 2) <|
  .mstore (x 3) (x 1) <|
  .ret (x 1) (w 64)

def branching : Code :=
  .branch (.bin .lt (cd 0) (cd 32))
    (.sstore .persistent (w 0) (w 1) .stop)
    (.sstore .persistent (w 0) (w 2) .stop)

def endings : Code :=
  .branch (cd 0) (.panic 0x11) <|
  .branch (cd 32) (.revert (w 0) (w 0)) <|
  .branch (cd 64) .stop (.revert (w 0) (cd 96))

def joining : Code :=
  .sload 1 .persistent (w 0) <|
  .join 0 [2, 3] (.sstore .persistent (x 2) (.bin .sub (x 3) (x 1)) .stop) <|
  .branch (cd 0) (.jump 0 [cd 32, w 7]) (.jump 0 [w 5, cd 64])

def looping : Code :=
  .sload 1 .persistent (w 0) <|
  .loop (cd 0) 2 [3, 4] [w 0, x 1]
    (.continue_ [.bin .add (x 3) (x 2), .bin .sub (x 4) (x 1)])
    (.sstore .persistent (x 3) (x 4) .stop)

/-- A loop that allocates in each turn and leaves it early to a join point. -/
def allocating : Code :=
  .join 0 [1] (.ret (x 1) (w 32)) <|
  .loop (cd 0) 2 [3] [w 0]
    (.alloc 4 (w 32) <|
      .mstore (x 4) (x 2) <|
      .branch (.bin .eq (x 2) (cd 32)) (.jump 0 [x 4]) (.continue_ [x 4]))
    (.ret (x 3) (w 32))

def procedures : Code :=
  .proc 0 [1, 2]
    (.sload 3 .persistent (.bin .add (x 1) (x 2)) (.yield [x 3, .bin .sub (x 1) (x 2)])) <|
  .invoke 0 [cd 0, cd 32] [4, 5] <|
  .invoke 0 [x 5, x 4] [6, 7] <|
  .sstore .persistent (x 6) (x 7) .stop

/-- A procedure that allocates, invoked in a loop. -/
def procedureLoop : Code :=
  .proc 0 [1] (.alloc 2 (x 1) (.mstore (x 2) (x 1) (.yield [x 2]))) <|
  .loop (cd 0) 3 [4] [w 0]
    (.invoke 0 [x 3] [5] (.invoke 0 [x 5] [6] (.continue_ [x 6])))
    (.ret (x 4) (w 32))

/-- Twenty words live at once: some are kept in cells. -/
def spills : Code :=
  (List.range 20).foldr (fun i k => .sload (i + 1) .persistent (w (i + 1)) k) <|
  (List.range 20).foldr (fun i k => .sstore .persistent (w (i + 1)) (x (i + 1)) k) .stop

/-- A constructor: reads its argument after the runtime code and deploys. -/
def constructor : Code :=
  .codecopy (w 0) (.bin .add (.env .codeEnd) (w 32)) (w 32) <|
  .mload 1 (w 0) <|
  .sstore .persistent (w 0) (x 1) <|
  .deploy

/-- A name bound again while its first value is still on the stack. -/
def shadowed : Code :=
  .sload 1 .persistent (w 10) <|
  .sload 2 .persistent (w 11) <|
  .sload 2 .persistent (w 12) <|
  .sstore .persistent (w 7) (x 1) <|
  .sstore .persistent (w 0) (x 2) .stop

/-- The code `emitted` returns for `shadowed`: the second value is read. -/
def shadowedCode : Array Instr :=
  #[lit 10, .op .sload, lit 11, .op .sload, lit 12, .op .sload, .op (.swap 1), lit 7,
    .op .sstore, .op (.swap 0), lit 0, .op .sstore, .op .stop]

/-- Code for `shadowed` that stores the first value of the name bound
twice: what `emitted` returned for it before 2026-12-13. -/
def stale : Array Instr :=
  #[lit 10, .op .sload, lit 11, .op .sload, lit 12, .op .sload, .op (.swap 1), lit 7,
    .op .sstore, lit 0, .op .sstore, .op .stop]

/-- A name the emitter recomputes, bound again. -/
def recomputed : Code :=
  .let_ 1 (.env .codesize) <|
  .sstore .persistent (w 0) (x 1) <|
  .let_ 1 (.un .iszero (cd 0)) <|
  .sstore .persistent (w 1) (x 1) .stop

/-- The code `emitted` returns for `recomputed`. -/
def recomputedCode : Array Instr :=
  #[.op .codesize, lit 0, .op .sstore, lit 0, .op .calldataload, .op .iszero, lit 1,
    .op .sstore, .op .stop]

/-- Code for `recomputed` that recomputes the name's first value: what
`emitted` returned for it before 2026-12-13. -/
def recomputedStale : Array Instr :=
  #[.op .codesize, lit 0, .op .sstore, lit 0, .op .calldataload, .op .iszero, .op .codesize,
    lit 1, .op .sstore, .op .stop]

/-- A loop whose state shadows a variable that a later start reads. -/
def loopShadowed : Code :=
  .sload 1 .persistent (w 0) <| .sload 2 .persistent (w 1) <|
  .loop (cd 0) 3 [2, 4] [x 1, x 2]
    (.continue_ [.bin .add (x 2) (x 3), x 4])
    (.sstore .persistent (x 2) (x 4) <| .sstore .persistent (w 9) (x 1) .stop)

/-- Code for `loopShadowed` that starts the loop with the new name's word:
what `emitted` returned for it before 2026-12-13. -/
def loopStale : Array Instr :=
  #[lit 0, .op .sload, lit 1, .op .sload, lit 0, .op .calldataload, lit 0, .op (.dup 3),
    .op (.dup 0), .label 0, .op (.dup 3), .op (.dup 3), .op .lt, .op .iszero, .pushLabel 1,
    .op .jumpi, lit 1, .op (.dup 3), .op .add, .op (.dup 3), .op (.dup 3), .op .add,
    .op (.dup 2), .op (.swap 2), .op .pop, .op (.swap 2), .op .pop, .op (.swap 2), .op .pop,
    .pushLabel 0, .op .jump, .label 1, .op (.swap 0), .op .sstore, .op (.swap 2), lit 9,
    .op .sstore, .op .stop]

/-- A join point whose parameter shadows a variable of its declaration. -/
def joinShadowed : Code :=
  .sload 1 .persistent (w 0) <| .sload 2 .persistent (w 1) <|
  .join 0 [1] (.sstore .persistent (x 1) (x 2) .stop) <|
  .branch (cd 0) (.jump 0 [cd 32]) (.jump 0 [x 2])

/-- Results of invocations that shadow variables alive. -/
def resultsShadowed : Code :=
  .proc 0 [1] (.sload 2 .persistent (x 1) (.yield [x 2, .bin .add (x 1) (w 1)])) <|
  .sload 3 .persistent (w 5) <| .sload 4 .persistent (w 6) <|
  .invoke 0 [x 3] [4, 3] <| .invoke 0 [x 4] [5, 6] <|
  .sstore .persistent (x 3) (x 4) <| .sstore .persistent (x 5) (x 6) .stop

/-- A name bound again to an expression of itself, twice. -/
def letsShadowed : Code :=
  .sload 1 .persistent (w 0) <|
  .let_ 1 (.bin .add (x 1) (w 1)) <| .let_ 1 (.bin .mul (x 1) (x 1)) <|
  .sstore .persistent (w 0) (x 1) .stop

/-- The body of `deepReturn`: twelve words dead under four results. -/
def deepBody : Code :=
  (List.range 12).foldr (fun i k => .sload (i + 10) .persistent (w i) k) <|
  .yield [cd 0, cd 32, cd 64, cd 96]

/-- A procedure whose return label lies beyond `DUP`'s reach under its
results unless the dead words above it are dropped. -/
def deepReturn : Code :=
  .proc 0 [] deepBody <|
  .invoke 0 [] [1, 2, 3, 4] <|
  .sstore .persistent (x 1) (x 2) <| .sstore .persistent (x 3) (x 4) .stop

/-- The code before the dead words and the results. -/
def deepStart : Array Instr :=
  #[.call 0 1 0 4, .label 1, .op (.swap 1), .op (.dup 3), .op .sstore, .op .sstore, .op .stop,
    .label 0]

/-- The twelve loads and the four results. -/
def deepLoads : Array Instr := ((List.range 12).toArray.flatMap fun i => #[lit i, .op .sload])

def deepResults : Array Instr := #[0, 32, 64, 96].flatMap fun n => #[lit n, .op .calldataload]

/-- The code `emitted` returns for `deepReturn`: the dead words popped,
the label kept on the stack. -/
def deepCode : Array Instr :=
  deepStart ++ deepLoads ++ .replicate 12 (.op .pop) ++ deepResults ++
    #[.op (.dup 4), .op (.swap 4), .op .pop] ++
    #[.op (.swap 0), .op (.swap 1), .op (.swap 2), .op (.swap 3)] ++
    #[.leave]

/-- Code for `deepReturn` that keeps the label in a cell, stores it and
jumps to the word loaded: what `emitted` returned for it before
2026-12-13. -/
def deepSpilled : Array Instr :=
  deepStart ++ #[.op (.dup 0), lit 0x60, .op .mstore] ++ deepLoads ++ deepResults ++
    #[lit 0x60, .op .mload] ++
    ((List.range 13).toArray.flatMap fun _ => #[.op (.swap 4), .op .pop]) ++
    ((List.range 2).toArray.flatMap fun _ => #[3, 2, 1, 0].map fun k => .op (.swap k)) ++
    #[.leave]

/-- The certificate `deepSpilled` was emitted with: one cell. -/
def deepCert : Emit.Check.Certificate :=
  { frame := 64, heapBase := 128, runtimeSize := 0
    bodies := [{ entry := 0, params := [], code := deepBody, results := 4, fresh := false
                 floor := 96 }] }

/-- Sixteen results: their procedure cannot return. -/
def tooMany : Code :=
  .proc 0 [] (.yield ((List.range 16).map fun i => cd (32 * i))) <|
  .invoke 0 [] ((List.range 16).map (· + 1)) .stop

/-- Variables kept in cells, read after an invocation. -/
def acrossInvoke : Code :=
  .proc 0 [100] (.yield [.bin .add (x 100) (w 1)]) <|
  (List.range 20).foldr (fun i k => .sload (i + 1) .persistent (w (i + 1)) k) <|
  .invoke 0 [x 20] [21] <|
  (List.range 21).foldr (fun i k => .sstore .persistent (w (i + 1)) (x (i + 1)) k) .stop

/-- `acrossInvoke` with a procedure that keeps variables in cells too. -/
def bodySpills : Code :=
  .proc 0 [100]
    ((List.range 20).foldr (fun i k => .sload (i + 101) .persistent (.bin .add (x 100) (w i)) k) <|
      (List.range 20).foldr (fun i k => .sstore .persistent (w (i + 1)) (x (i + 101)) k) <|
      .yield [x 100]) <|
  (List.range 20).foldr (fun i k => .sload (i + 1) .persistent (w (i + 1)) k) <|
  .invoke 0 [x 20] [21] <|
  (List.range 21).foldr (fun i k => .sstore .persistent (w (i + 1)) (x (i + 1)) k) .stop

/-- A loop right after an invocation: its head follows the label the
procedure returns to. -/
def loopAfterInvoke : Code :=
  .proc 0 [1] (.yield [x 1]) <|
  .invoke 0 [cd 0] [2] <|
  .loop (x 2) 3 [4] [w 0] (.continue_ [.bin .add (x 4) (x 3)]) (.ret (x 4) (w 32))

/-- A word bound before a join point and first pushed after it is declared:
the jumps leave it under their argument. -/
def later : Code :=
  .let_ 1 (cd 0) <|
  .join 0 [2] (.sstore .persistent (x 2) (x 1) .stop) <|
  .branch (.bin .lt (x 1) (w 5)) (.jump 0 [.bin .add (x 1) (w 1)]) (.jump 0 [x 1])

/-- The code `emitted` returns for `later`, which the check refused before
2026-12-13 for the word under the argument. -/
def laterCode : Array Instr :=
  #[lit 0, .op .calldataload, lit 5, .op (.dup 1), .op .lt, .pushLabel 1, .op .jumpi,
    .op (.dup 0), .pushLabel 0, .op .jump, .label 1, lit 1, .op (.dup 1), .op .add,
    .pushLabel 0, .op .jump, .label 0, .op .sstore, .op .stop]

/-- A test that the emitter's code for a program is accepted and is `code`. -/
def emits (name : String) (program : Code) (code : Array Instr) : Test :=
  { name := s!"emit check: {name}"
    check := do
      verdict program scratch 0
      unless (← Emit.emitted program scratch) == code do throw "other code emitted" }

/-- Distinct arguments above discarded words. The checker must recover
every argument in order, including words reloaded from cells. -/
def landing (width discarded : Nat) : Code :=
  let params := List.range width
  let args := params.map fun i => w (i + 1)
  .join 0 params .stop <|
    (List.range discarded).foldr (fun i k => .sload (width + i) .persistent (w i) k)
      (.jump 0 args)

/-- Keep an outer word alive across each turn. Every state word feeds
the next turn or the result, including the ones that move to cells. -/
def carried (width : Nat) : Code :=
  let state := (List.range width).map (· + 2)
  let body := Code.continue_ ((state.rotateLeft 1).map x)
  let finish := state.foldr (fun v k => Code.sstore .persistent (w v) (x v) k)
    (.sstore .persistent (w 0) (x 0) .stop)
  .sload 0 .persistent (w 0) <| .loop (cd 0) 1 state (state.map w) body finish

def landings : Test :=
  { name := "emit check: every stack rotation and wide landings"
    check := do
      for width in [1:21] do
        for discarded in [1:min width 16 + 1] do
          let _ ← Emit.emittedChecked (landing width discarded) scratch
      let _ ← Emit.emittedChecked (landing 64 33) scratch
      for width in [14, 15, 16, 17, 32, 64] do
        let _ ← Emit.emittedChecked (carried width) scratch }

def wrongLanding : Test :=
  refuses "a wide jump restoring cells in the wrong order" "lands with other words"
    (landing 20 3) (beforeJump 0 (.op (.swap 0)))

/-- Last-use scheduling must preserve storage operands and signed comparison order. -/
def scheduling : List Test :=
  let store : Code := .sload 1 .persistent (w 0) <| .sstore .persistent (x 1) (w 7) .stop
  let signed : Code := .sload 1 .persistent (w 0) <|
    .sstore .persistent (w 1) (.bin .slt (x 1) (w 9)) .stop
  let deeper : Code := .sload 1 .persistent (w 0) <| .sload 2 .transient (w 1) <|
    .sstore .persistent (w 2) (.bin .add (x 1) (w 9)) <|
    .sstore .transient (w 1) (x 2) .stop
  let wide := 2^224 + 271828
  let cached : Code := .sload 1 .persistent (w wide) <|
    .sstore .transient (w wide) (.bin .add (x 1) (w 9)) .stop
  let packed := fun (r : Region) =>
    (Code.sstore r (w 3) (.bin .add (cd 4) (w 1)) <|
      .sload 1 r (w 3) <| .sstore r (w 4) (x 1) .stop).remember
  [ emits "carry a wide word across effects" cached
      #[lit wide, .op (.dup 0), .op .sload, lit 9, .op .add, .op (.dup 1), .op .tstore, .op .stop],
    refuses "reusing the wrong word" "differ" cached
      (replace (· == .op (.dup 1)) (fun _ => .op (.dup 0))),
    emits "forward a computed persistent word" (packed .persistent)
      #[lit 1, lit 4, .op .calldataload, .op .add, .op (.dup 0), lit 3, .op .sstore,
        lit 4, .op .sstore, .op .stop],
    emits "forward a computed transient word" (packed .transient)
      #[lit 1, lit 4, .op .calldataload, .op .add, .op (.dup 0), lit 3, .op .tstore,
        lit 4, .op .tstore, .op .stop],
    emits "consume the slot on its last use" store
      #[lit 0, .op .sload, lit 7, .op (.swap 0), .op .sstore, .op .stop],
    emits "mirror signed comparison on a last use" signed
      #[lit 0, .op .sload, lit 9, .op .sgt, lit 1, .op .sstore, .op .stop],
    emits "a last use below another variable" deeper
      #[lit 0, .op .sload, lit 1, .op .tload, .op (.swap 0), lit 9, .op .add, lit 2,
        .op .sstore, lit 1, .op .tstore, .op .stop],
    refuses "an exchanged store key and value" "differ" store (drop (· == .op (.swap 0))),
    refuses "a signed comparison without mirroring" "differ" signed
      (replace (· == .op .sgt) (fun _ => .op .slt)) ]

def programTests : List Test :=
  [ accepts "loads, stores, copies, hashes, logs and account reads" effects,
    accepts "every operation and fact of the call" arithmetic,
    accepts "calls, what they return and a revert with it" calls,
    accepts "contract creation with and without salt" creations,
    accepts "allocations" allocation,
    accepts "a branch" branching,
    accepts "panics, reverts and a stop" endings,
    accepts "a join point" joining,
    accepts "a loop" looping,
    accepts "a loop that allocates and leaves early" allocating,
    accepts "procedures" procedures,
    accepts "a procedure that allocates, in a loop" procedureLoop,
    accepts "variables kept in cells" spills,
    accepts "a constructor" constructor (size := 100),
    emits "a name bound again while its first value is on the stack" shadowed shadowedCode,
    emits "a name the emitter recomputes, bound again" recomputed recomputedCode,
    accepts "a loop whose state shadows what a later start reads" loopShadowed,
    accepts "a join point whose parameter shadows a variable" joinShadowed,
    accepts "results that shadow variables alive" resultsShadowed,
    accepts "a name bound again to an expression of itself" letsShadowed,
    emits "a return label under dead words, kept on the stack" deepReturn deepCode,
    { name := "emit check: a return label buried under sixteen results is an error"
      check := match Emit.emitted tooMany scratch with
        | .ok _ => throw "emitted"
        | .error why =>
          unless (why.splitOn "where the procedure returns").length > 1 do
            throw s!"failed for: {why}" },
    accepts "variables kept in cells across an invocation" acrossInvoke,
    accepts "cells of a procedure and of its invoker" bodySpills,
    accepts "a loop right after an invocation" loopAfterInvoke,
    emits "a word pushed after its join point is declared" later laterCode ]

def mutationTests : List Test :=
  let stores : Code :=
    .sstore .persistent (cd 0) (cd 32) <| .sstore .persistent (cd 64) (w 1) .stop
  let difference : Code := .sstore .persistent (w 0) (.bin .sub (cd 0) (cd 32)) .stop
  let pair : Code :=
    .sload 1 .persistent (w 10) <| .sload 2 .persistent (w 11) <|
    .sstore .persistent (x 1) (x 2) <| .sstore .persistent (w 0) (x 2) .stop
  [ refuses "STATICCALL in place of DELEGATECALL" "delegatecall" calls
      (replace (· == .op .delegatecall) fun _ => .op .staticcall),
    refuses "a larger value-call gas operand" "differ" calls
      (replace (· == lit 17_700) fun _ => lit 20_000),
    refuses "a constant in place of GAS" "differ"
      (.call 1 ⟨.static, .all⟩ (cd 0) (w 0) (w 0) (w 0) (w 0) (w 0) .stop)
      (replace (· == .op .gas) fun _ => lit 15),
    refuses "GAS in place of a delegate gas limit" "differ" calls
      (replace (· == lit 50_000) fun _ => .op .gas),
    refuses "CREATE in place of CREATE2" "create2" creations
      (replace (· == .op .create2) fun _ => .op .create),
    refuses "exchanged CREATE operands" "differ" creations
      (insertBefore (· == .op .create) (.op (.swap 0))),
    refuses "a dropped store" "sstore" stores (drop (· == .op .sstore)),
    refuses "exchanged operands of a subtraction" "differ" difference
      (insertBefore (· == .op .sub) (.op (.swap 0))),
    refuses "exchanged arms of a branch" "differ" branching negateBranch,
    refuses "a wrong variable read from the stack" "differ" pair
      (replace (fun | .op (.dup _) => true | _ => false)
        fun | .op (.dup k) => .op (.dup (k + 1)) | i => i),
    refuses "a variable read from the wrong cell" "differ" spills fun code =>
      match findBefore code (pushes 0x60) (.op .mload) with
      | some i => code.set! i (lit 0x80)
      | none => code,
    refuses "a loop keeping the wrong state" "lands with other words" looping
      (beforeJump 0 (.op (.swap 0))),
    refuses "a loop that tests the wrong way" "tests another word" looping
      (drop (· == .op .iszero)),
    refuses "a procedure returning to the wrong label" "invocation" procedures
      (replace (fun | .call _ 1 _ _ => true | _ => false)
        fun | .call e _ t l => .call e 2 t l | i => i),
    refuses "a jump to a join point with a word more" "lands with other words" joining
      (beforeJump 0 (lit 0)),
    refuses "jumps to a join point at different labels" "differ" joining
      (replace (· == .pushLabel 0) fun _ => .pushLabel 1),
    refuses "an allocation that leaves the counter behind" "counter" allocating fun code =>
      match findBefore code (pushes 64) (.op .mstore) with
      | some i => (code.eraseIdx! (i + 1)).set! i (.op .pop)
      | none => code,
    refuses "a capacity failure with the wrong panic payload" "ending"
      (.limit .allocation (w (2 ^ 64 - 32)) (w 32))
      (replace (pushes 0x41) fun _ => lit 0x11),
    refuses "a panic with another code" "ending" endings
      (replace (pushes 0x11) fun _ => lit 0x12),
    refuses "a constructor deploying other bytes" "ending" constructor
      (replace (pushes 100) fun _ => lit 99) (size := 100),
    refuses "a label defined twice" "twice" joining fun code => code.push (.label 0),
    refusesCode "a name bound twice read at its first value" "differ" shadowed stale
      { frame := 64, heapBase := 96, runtimeSize := 0 },
    refusesCode "a name bound twice recomputed as its first value" "differ" recomputed
      recomputedStale { frame := 64, heapBase := 96, runtimeSize := 0 },
    refusesCode "a loop started with a shadowing name's word" "starts with other words"
      loopShadowed loopStale { frame := 64, heapBase := 96, runtimeSize := 0 },
    refusesCode "a return label stored in a cell" "expected" deepReturn deepSpilled deepCert,
    refuses "a jump leaving a word more under its argument" "heights" later fun code =>
      beforeJump 0 (.op (.swap 0)) (beforeJump 0 (lit 0) code),
    refuses "a procedure writing its invoker's cell" "expected" bodySpills fun code =>
      match find code (· == .label 0) with
      | some start =>
        match position code fun i =>
            start < i && code[i]! == lit 0x100 && code[i + 1]? == some (.op .mstore) with
        | some i => code.set! i (lit 0x60)
        | none => code
      | none => code ]

/-! ## The example contracts -/

/-- The contracts whose code is checked: those `Artifacts.lean` lists, and
`Flow`, whose words pushed after a join point's declaration the check once
refused. -/
def contracts : List (String × Contract) :=
  [ ("Token", Omegyu.Std.Token.contract), ("ManagedToken", Examples.ManagedToken.contract.toContract),
    ("Vault", Omegyu.Std.Vault.contract.toContract), ("VaultOpen", Tests.Vault.unlocked),
    ("TokenReader", Examples.TokenReader.contract.toContract),
    ("Wrapped", Examples.Wrapped.contract), ("Guestbook", Tests.Interop.guestbook),
    ("Sums", Tests.Sum.contract), ("Stored", Tests.Stored.contract),
    ("Books", Tests.Stored.books), ("Topics", Tests.Topics.contract),
    ("Flow", Tests.Flow.contract) ]

def exampleTests : List Test :=
  contracts.flatMap fun (name, c) => [true, false].map fun share =>
    { name := s!"emit check: the code of {name} is checked{if share then "" else ", unshared"}"
      check := do
        let slots := slots c
        let (program, scratch) ← lowered slots (runtime c) share
        (verdict program scratch 0).mapError ("runtime: " ++ ·)
        let deployed ← assembled (← Emit.emitted program scratch)
        let (program, scratch) ← lowered slots (creation c deployed.size) share
        (verdict program scratch deployed.size).mapError ("creation: " ++ ·) }

def tests : List Test := [landings, wrongLanding] ++ scheduling ++
  programTests ++ mutationTests ++ exampleTests

end Tests.EmitCheck
