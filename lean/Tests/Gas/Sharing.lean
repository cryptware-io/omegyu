import Omegyu.Compile.Resources.Prague
import Tests.Unit

/-! # Shared suffixes, hash collisions and unequal path lengths -/

namespace Tests.Gas.Sharing

open Omegyu Evm.Gas

/-- Only the standalone JUMPDEST is a legal target. The last PUSH2 reads
one byte from the code and one zero beyond its end. -/
private def instructions : Stack.Image :=
  Stack.image ⟨#[0x61, 0x5b, 0xff, 0x5b, 0x5f, 0x61, 0x5b]⟩

example : (List.range 8).filter instructions.marked = [3] ∧
    instructions.read 0 = .push 2 0x5bff ∧ instructions.read 4 = .push 0 0 ∧
    instructions.read 5 = .push 2 0x5b00 ∧ instructions.read 7 = .stop := by
  decide +kernel

/-- These tests isolate traversal from the EVM transfer function. -/
private def network (children : Nat → Option (List Nat)) (index : Option (Analysis.Index Nat) := none) :
    Analysis Nat Compile.Calls.prague.oracle where
  index := index
  inspect i := (children i).map fun xs => ({ work := 1 }, xs)
  terminal _ := none
  holds _ _ _ _ _ := False
  sound := by intros; contradiction

/-- Node 2 can reach the last node directly or through node 1. -/
private def graph (key : Nat → UInt64) : Analysis Nat Compile.Calls.prague.oracle :=
  network (fun i => some (match i with
    | 0 => []
    | 1 => [0]
    | 2 => [0, 1]
    | i + 3 => [i + 2, i + 2])) (some ⟨some ∘ key, inferInstance⟩)

private def sharing : Except String Unit := do
  for index in [hash, fun _ => 0] do
    let model := graph index
    unless (model.solve 3 2).map Estimate.work == some 3 do throw "wrong suffix on collision"
    if (model.solve 2 2).isSome then throw "reused a suffix beyond the path budget"
  for size in [32, 64, 128, 256, 512] do
    let (table, result) := Analysis.Memo.visit (graph UInt64.ofNat)
      Analysis.aggregate (size + 1) size {}
    let .known height cost _ _ := result | throw "incomplete traversal"
    unless table.size == size + 1 && height == table.size && cost.work == height do
      throw "expected one summary per node"

/-- Paths up to the default certificate depth, a wide successor list,
and a miss after a complete sibling. No index is required for traversal. -/
private def traversal : Except String Unit := do
  let chain := network fun n => some (if n = 0 then [] else [n - 1])
  let longest := 4096
  unless (chain.solve longest (longest - 1)).map Estimate.work == some longest do
    throw "last instruction dropped"
  if (chain.solve longest longest).isSome then throw "ran past the inspection depth"
  let children := fun n => some (if n = longest then List.range longest else [])
  let fan := network children
  let order : Analysis.Algebra Nat (List Nat) := ⟨[], (· ++ ·), fun x _ _ xs => x :: xs⟩
  unless fan.shared order 2 longest == some (longest :: List.range longest) do
    throw "lost or reordered a successor"
  let missing := network fun n => if n + 1 = longest then none else children n
  if (missing.shared order 2 longest).isSome then throw "ignored a failed sibling"

example : (Stack.Access.compact { names := [.var 1, .lit 8, .var 1] }).names =
    [.var 0, .lit 8, .var 0] := by decide +kernel

private def names : Except String Unit := do
  let s : Stack.Access := {
    fresh := 400, names := [.var 7, .lit 5, .var 7, .var 21],
    slots := [.var 21, .var 23, .lit 8], accounts := [.var 7], written := some (.var 21, .var 7) }
  let expected : Stack.Access := {
    fresh := 4, names := [.var 0, .lit 5, .var 0, .var 3],
    slots := [.var 3, .lit 8], accounts := [.var 0], written := some (.var 3, .var 0) }
  unless s.compact == expected && expected.compact == expected do throw "alias or warmth lost"
  unless ({ s with written := some (.var 21, .var 23) }.compact).written.isNone do
    throw "retained a dead value"
  let selector := Stack.Value.excluding 224 [1, 2, 3, 4, 5]
  unless selector.atMost 20 == selector do throw "forgot an exclusion"

/-- Init code is transaction data. Both the intrinsic charge and long
instruction histories have to fit the browser's interpreter stack. -/
private def charges : Except String Unit := do
  let n := 49_152
  let data : ByteArray := ⟨Array.ofFn (fun i : Fin n => if i.val % 2 == 0 then 0 else 1)⟩
  let t : Envelope := { sender := 1, to := none, gas := 1_000_000, data, access := [(3, [1, 2])] }
  unless t.intrinsic == 53_000 + 10 * n + 2 * (n / 32) + 6_200 do
    throw "wrong creation charge"
  let xs : History := .external ⟨42, 35, 25, by decide⟩ :: List.replicate n (.fee 3)
  unless xs.gross == 3 * n + 25 && xs.known == 3 * n do
    throw "wrong local or external charge"

def tests : List Test :=
  [ ⟨"gas: long deployment payloads and transaction traces", charges⟩,
    ⟨"gas: memoized diamonds, depth and collisions", sharing⟩,
    ⟨"gas: deep and wide traversals keep order and propagate failure", traversal⟩,
    ⟨"gas: canonical live aliases and selector exclusions", names⟩ ]

end Tests.Gas.Sharing
