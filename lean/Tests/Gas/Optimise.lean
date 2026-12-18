import Tests.Gas.Native
import Omegyu.Ir.Law.Memory

/-!
# Cost and safety checks for storage, scratch memory and stack scheduling

Compare metered executable code, including the checked emitter and assembler.
The general laws live in Ir.Law.Memory, Ir.Law.Storage and Assembly.Law.Sound.
-/

namespace Tests.Gas.Optimise

open Omegyu Evm Tests.Gas.Transaction

private def journal : Except String Unit := do
  let base := ((initial.sstore target 7 9).tstore target 7 13).sstore sender 7 123
  let start := Ir.Machine.resumed target {} initial base
  let m := ((start.put .persistent 7 10).put .transient 7 14).put .persistent 8 1
  let w := m.snapshot target
  expect "before callback" (w.sload target 7, w.tload target 7, w.sload target 8,
    w.sload sender 7) (10, 14, 1, 123)
  let restored := ((m.put .transient 7 13).put .persistent 7 9).put .persistent 8 0
  unless restored.writes.isEmpty && restored.transientWrites.isEmpty do
    throw "the original values still require replay"
  let after := Ir.Machine.resumed target m w ((w.sstore target 7 77).tstore target 7 88)
  let seen := after.snapshot target
  expect "child writes prevail" (seen.sload target 7, seen.tload target 7) (77, 88)

private def barriers : Except String Unit := do
  let zero := Ir.Expr.lit 0
  let key := Ir.Expr.var 1
  let dead := Ir.Remember.overwritten .persistent key
  let replace := Ir.Code.sstore .persistent key zero .stop
  unless dead (.branch key (.let_ 2 zero replace) (.panic 17)) do
    throw "missed an overwrite on every surviving path"
  let call := Ir.Code.call 2 ⟨.ordinary, .all⟩ zero zero zero zero zero zero replace
  for path in [Ir.Code.branch key replace .stop, .let_ 1 zero replace,
      .sstore .transient key zero .stop, .sstore .persistent zero key .stop,
      .sload 2 .persistent key replace, call] do
    if dead path then throw "a live store disappeared"
  let k := Ir.Remember.Known.learn {} (.word key zero)
  let tail := Ir.Code.mload 2 key .stop
  unless k.loaded? key == some zero do throw "symbolic offset lost"
  for rest in [Ir.Code.mstore8 zero key tail, .let_ 1 zero tail,
      .call 2 ⟨.ordinary, .all⟩ zero zero zero zero key (.lit 32) tail] do
    match Ir.Remember.walk k rest with
    | .mstore8 _ _ (.mload ..) | .let_ _ _ (.mload ..)
    | .call _ _ _ _ _ _ _ _ (.mload ..) => pure ()
    | _ => throw "forwarded a word past an unknown write or rebound address"

/-- A back edge forgets exactly the affected areas. At a call the
callee may reenter the contract, even with an empty output buffer. -/
private def loopFacts : Except String Unit := do
  let zero := Ir.Expr.lit 0
  let value := Ir.Expr.var 4
  let facts := ((({} : Ir.Remember.Known).learn (.word zero value)).learn
    (.slot .persistent zero value)).learn (.slot .transient zero value)
  let again := Ir.Code.continue_ []
  let call := Ir.Code.call 5 ⟨.ordinary, .all⟩ zero zero zero zero zero zero again
  let both := Ir.Code.branch value (.sstore .persistent zero value again)
    (.sstore .transient zero value again)
  for (body, memory, persistent, transient) in [
      (again, true, true, true), (.mstore8 value zero again, false, true, true),
      (.sstore .persistent value zero again, true, false, true),
      (.sstore .transient value zero again, true, true, false),
      (both, true, false, false), (call, false, false, false)] do
    let known := facts.invariant body
    expect "loop memory" (known.loaded? zero).isSome memory
    expect "loop storage" (known.slot? .persistent zero).isSome persistent
    expect "loop transient" (known.slot? .transient zero).isSome transient
  let guard := Ir.Expr.bin .lt (.var 1) value
  for (count, state, known) in [(value, [2], true), (value, [4], false),
      (value, [1], false), (.var 1, [2], false)] do
    let k := Ir.Facts.inLoop [] count 1 state
    expect "loop shadowing" (guard.known k == .lit 1) known

/-- A preheader read feeds every turn in both storage regions. Check the
executed bytes and result, including when the loop is empty. -/
private def repeatRead : Except String Unit := do
  for region in [Region.persistent, .transient] do
    let key := Ir.Expr.lit 9
    let code := Ir.Code.sload 0 region key <| .loop (.input .calldata (.lit 0)) 1 [2] [.var 0]
      (.sload 3 region key (.continue_ [.bin .add (.var 2) (.var 3)]))
      (.mstore (.lit 0) (.var 2) (.ret (.lit 0) (.lit 32)))
    let emit (c : Ir.Code) := do
      Compile.assembled (← Compile.Emit.emittedChecked c 32).1
    let raw ← emit code
    let fast ← emit code.remember
    for n in [0, 1, 10] do
      let execute (bytes : ByteArray) := do
        let w := (initial.installCode target bytes).sstore target 9 7
        Transaction.run w (tx (some target) (wordBytes [n]))
      let a ← execute raw
      let b ← execute fast
      let expected := U256.toBytes (if region == .persistent then 7 * (n + 1) else 0)
      unless a.success && b.success && Native.output a == expected && Native.output b == expected do
        throw "incorrect loop read"
      if n == 10 && b.gasUsed + 900 > a.gasUsed then throw "loop reloads survived emission"

private def packed : Except String Unit := do
  let p ← Compile.compile Examples.ExplicitLayout.contract
  for sample in (← totals).drop 1 do
    let writes := sample.receipt.events.filterMap fun
      | .instruction 0 pc _ _ _ => p.runtime.data[pc]?.filter (fun b => b == 0x55 || b == 0x5d)
      | _ => none
    expect "one persistent and one transient store" writes [0x55, 0x5d]

private def cost (bytes expected : ByteArray) : Except String Nat := do
  let r ← Transaction.run (initial.installCode target bytes) (tx (some target))
  unless r.success && Native.output r == expected do throw "unexpected output"
  return r.gasUsed

private def scratch : Except String Unit := do
  let a := Ir.Expr.lit 0
  let b := Ir.Expr.lit 32
  let v := Ir.Expr.lit 42
  let code := Ir.Code.mstore a v <| .mstore b v <| .keccak 0 a b <|
    .mcopy b a b <| .keccak 1 b b <| .mstore a (.var 0) <| .mstore b (.var 1) <| .ret a (.lit 64)
  let emit (c : Ir.Code) := do
    Compile.assembled (← Compile.Emit.emittedChecked c 64).1
  let d := Keccak.hash (U256.toBytes 42)
  let slow ← emit code
  let fast ← emit code.remember
  let before ← cost slow (d ++ d)
  let after ← cost fast (d ++ d)
  unless after < before && fast.size < slow.size do
    throw s!"scratch gas {before} → {after}, bytes {slow.size} → {fast.size}"
  let k := (Ir.Remember.Known.learn {} (.word a v)).learn (.word b a)
  if k.sameBytes a b b || k.sameBytes a b (.lit 31) then throw "different bytes treated as equal"

/-- The two ABI limits have the same projection. A third failure word
must survive grouping. AND, unlike OR, can observe individual bits. -/
private def guards : Except String Unit := do
  let x := Ir.Expr.input .calldata (.lit 0)
  let y := Ir.Expr.input .calldata (.lit 32)
  let high := Ir.Expr.bin .shr (.lit 160)
  let insufficient := Ir.Expr.bin .lt (.env .calldatasize) (.lit 64)
  let reject := Ir.Code.revert (.lit 0) (.lit 0)
  let check := fun w rest => Ir.Code.branch w reject rest
  let guarded := fun body => check (high x) <| check (high y) <| check insufficient body
  let .branch result _ .stop := (guarded .stop).fuse | throw "ABI guards did not fuse"
  unless result == .bin .or (high (.bin .or x y)) insufficient do
    throw "ABI projections did not share their shift"
  let test := Ir.Expr.bin .lt (.lit 0) x
  let bits := Ir.Expr.bin .and test y
  unless bits.test == bits && test.test == x do throw "zero demand crossed a bitwise use"
  unless (Ir.Expr.bin .eq (.lit 0) x).test == .un .iszero x do
    throw "zero equality survived in a branch"
  let forms : List (Ir.Expr × Ir.Expr) := [
    (.bin .lt x (.lit 1), .un .iszero x),
    (.bin .and (.un .iszero x) (.un .iszero y), .un .iszero (.bin .or x y)),
    (.un .iszero (.bin .sub x y), .bin .eq x y),
    (.bin .xor x (.lit (~~~0)), .un .not x)]
  for (e, result) in forms do
    unless e.fold == result do throw "value fold did not fire"
  let emit (c : Ir.Code) := do
    Compile.assembled (← Compile.Emit.emittedChecked c 0).1
  -- Prague's calldata floor hides the saving for bare guards. A storage
  -- write takes both versions above the floor, so the caller pays less too.
  for writes in [false, true] do
    let raw := guarded (if writes then .sstore .persistent (.lit 0) x .stop else .stop)
    let slow ← emit raw
    let fast ← emit raw.fuse
    unless fast.size < slow.size do throw "no byte saving after validation"
    for (xs, success) in [([(1 : U256), 2], true), ([1 <<< 160, 2], false),
        ([1, 1 <<< 160], false), ([0], false)] do
      let t := tx (some target) (wordBytes xs)
      let before ← Transaction.run (initial.installCode target slow) t
      let after ← Transaction.run (initial.installCode target fast) t
      expect "original acceptance" before.success success
      expect "fused acceptance" after.success success
      let stored : U256 := if writes && success then xs.headD 0 else 0
      expect "original storage" (before.settled.sload target 0) stored
      expect "fused storage" (after.settled.sload target 0) stored
      if success then
        unless after.events.gross < before.events.gross do throw "no saving in ABI execution gas"
        let floor := Fork.prague.fees.floor t
        if writes then
          unless floor < after.gasUsed && after.gasUsed < before.gasUsed do
            throw "no saving in the above-floor transaction charge"
        else
          expect "bare guards settle at the calldata floor" (before.gasUsed, after.gasUsed)
            (floor, floor)

/-- Generate valid depths and repeated subexpressions. Check the exact
proposed block so a rejected proposal cannot pass via the fallback. -/
private def blocks : Except String Unit := do
  let mut changed := 0
  for depth in [1:17] do
    let k : Fin 16 := ⟨(depth - 1) % 16, Nat.mod_lt _ (by decide)⟩
    let inputs := (Array.range depth).flatMap fun i =>
      #[Instr.op (.push 2 (BitVec.ofNat 256 (32 * i))), .op .calldataload]
    for op in [Op.add, .sub, .mul, .and, .shr, .slt] do
      let body : Array Compile.Assembly.Item := #[.op (.dup k), .op (.push 1 2), .op op, .op (.dup 0),
        .op (.swap 0), .op .pop, .op (.push 0 0), .op .mstore,
        .op (.push 1 32), .op (.push 0 0)]
      let b : Compile.Assembly.Block := ⟨1, body, .halt .return⟩
      let shorter := Compile.Assembly.Schedule.block .prague b
      if shorter.body != body then
        changed := changed + 1
        let program (items : Array Compile.Assembly.Item) :=
          inputs ++ items.map (·.instr) ++ #[.op .return]
        unless Compile.Assembly.Check.check (program body) (program shorter.body) do
          throw s!"rejected schedule at depth {depth}"
  unless changed == 96 do throw "a redundant copy survived"
  let raw := #[Instr.op .caller, .op .calldatasize, .op (.dup 1), .op (.dup 1), .op .mul,
    .op (.dup 2), .op (.dup 2), .op .mul, .op .add, .op (.push 0 0), .op .mstore,
    .op (.push 1 32), .op (.push 0 0), .op .return]
  let out := Compile.Assembly.optimiseChecked raw
  unless (out.filter (· == .op .mul)).size == 1 do throw "repeated product survived"
  let before ← cost (← assemble raw) (U256.toBytes 0)
  let after ← cost (← Compile.assembled raw) (U256.toBytes 0)
  unless after < before do throw "reused product did not save gas"

private def schedule : Except String Unit := do
  let mask : U256 := ~~~((1 <<< 56) - 1)
  let patterns : List (List Op × U256 × Nat) :=
    [([.calldatasize, .caller, .dup 1, .push 1 42, .swap 0], 42, 21021),
     ([.pushWord mask, .push 0 0], mask, 21019)]
  for (ops, word, gas) in patterns do
    let raw := (ops ++ [Op.mstore, .push 1 32, .push 0 0, .return]).toArray.map Instr.op
    let best := Compile.Assembly.optimise raw
    unless Compile.Assembly.Check.check raw best do throw "assembly validation failed"
    expect "scheduled transaction gas" (← cost (← Compile.assembled raw) word.toBytes) gas
  let original := #[Instr.op .calldatasize, .op .caller, .op (.dup 1), .op (.push 1 42),
    .op (.swap 0), .op .mstore, .op (.push 1 32), .op (.push 0 0), .op .return]
  let wrong := #[Instr.op .calldatasize, .op .caller, .op (.push 1 42), .op (.dup 1),
    .op .mstore, .op (.push 1 32), .op (.push 0 0), .op .return]
  if Compile.Assembly.Check.check original wrong then throw "accepted a stale copy depth"

def tests : List Test := [
  ⟨"gas: callback observes net writes in both regions", journal⟩,
  ⟨"gas: storage and memory alias barriers", barriers⟩,
  ⟨"gas: loop area and shadowing barriers", loopFacts⟩,
  ⟨"gas: reuse slots on a back edge", repeatRead⟩,
  ⟨"gas: packed writes reach the installed image once", packed⟩,
  ⟨"gas: equal buffers share a hash and avoid a copy", scratch⟩,
  ⟨"gas: group ABI guards and preserve rejection", guards⟩,
  ⟨"gas: validate whole-block operand schedules", blocks⟩,
  ⟨"gas: price and validate scheduled stack instructions", schedule⟩ ]

end Tests.Gas.Optimise
