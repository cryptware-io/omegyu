import Omegyu.Compile.Abi
import Tests.Gas.Loops
import Examples.Access.Quorum
import Examples.Assets.Airdrop
import Examples.Assets.Escrow

/-! # Resource evidence on ordinary builds and transaction-specific bills -/

namespace Tests.Gas.Build

open Omegyu Evm.Gas

private def calls : Except String Unit := do
  let build ← Loops.contract.build (fuel := 600)
  if build.certify.isOk then throw "claimed a uniform loop bound"
  unless build.entries.map Compile.ResourceEntry.route == Resources.routes Loops.contract do
    throw "missing dynamic routes"
  let json ← Lean.Json.parse build.artifact.compress
  let resources ← json.getObjVal? "resources"
  let rows ← (← resources.getObjVal? "routes").getArr?
  unless rows.size == build.entries.length do throw "incomplete JSON"
  let deployment := Transaction.tx none build.program.creation
  let created ← build.bill deployment {} Transaction.initial
  let state := created.receipt.settled
  let address := created.receipt.target
  let method ← build.toCompilation.certifyMethod Loops.ILoops.total.sig 10 (fuel := 600)
  let data := Loops.input [1, 2, 3]
  unless (method.quote data).isSome do throw "missing specialization"
  if (method.quote (Loops.input (List.replicate 11 1))).isSome then throw "escaped input domain"
  for (args, success) in [(data, true), (Loops.input [-1, 1], false), (Loops.input [2], true)] do
    let tx := Transaction.tx (some address) args
    let actual ← Transaction.run state tx
    let invoice ← build.bill tx {} state
    unless actual.usage == invoice.receipt.usage && invoice.receipt.success == success do
      throw "wrong transaction certificate"
  let other := Transaction.tx (some Transaction.target) data
  let tampered := state.installCode address (build.program.runtime ++ ⟨#[0]⟩)
  let underfunded := { deployment with gas := 100 }
  if (build.bill other {} state).isOk ||
      (build.bill (Transaction.tx (some address) data) {} tampered).isOk ||
      (build.bill (Transaction.tx none data) {} Transaction.initial).isOk ||
      (build.bill underfunded {} Transaction.initial).isOk then
    throw "wrong image, wrong payload or invalid envelope accepted"

/-- Projection order and a failed search must not change a later request.
Use the two independent folds as the reference for the product traversal. -/
private def estimates : Except String Unit := do
  let image ← Compile.Compilation.create Examples.Escrow.contract true
  let runtime := Stack.image image.program.runtime
  let init := Stack.image image.program.creation
  let calls := Compile.Calls.prague
  let model := Stack.checked runtime calls.replies
  for fuel in [0, 16, 1024] do
    let table := image.inspect calls fuel
    for row in table.entries.reverse do
      let root : Stack.Tracked := { input := row.route.input }
      unless row.byReply == Stack.byReply runtime calls.replies fuel root &&
          row.estimate == model.solve fuel root do
        throw "route estimates disagree with independent checks"
    let root : Stack.Tracked := { input := Resources.Route.receive.input }
    unless table.constructorCost == (Stack.checked init calls.replies).solve fuel root &&
        table.constructorByReply == Stack.byReply init calls.replies fuel root do
      throw "creation estimates disagree with independent checks"

private def ceilings : Except String Unit := do
  let build ← Examples.Wrapped.contract.build
  let checked ← build.certify
  unless build.entries.map Compile.ResourceEntry.estimate ==
      checked.build.report.items.map (some ·.2) do throw "static estimates drifted"
  let sig := Examples.Wrapped.IWrapped.deposit.sig
  if (build.certify [.method sig (.total 0)]).isOk ||
      (build.certify [.method sig {}, .method sig {}]).isOk ||
      (build.certify [.method { sig with mutability := .view } {}]).isOk then
    throw "invalid cap accepted"
  let entries := (List.range 1024).map fun i => Resources.Route.method { name := s!"f{i}", params := [] }
  let some idx := Resources.Index.create id entries | throw "wide index"
  unless entries.all (fun e => idx.table[e]? == some e) do throw "lost a route"
  if (Resources.Index.create id (entries ++ entries.take 1)).isSome then throw "accepted duplicate"

open Tests.Machine in
private def replies : Except String Unit := do
  let copy (offset : Nat) := [push0, push0, push0, push0, lit 42, Evm.Op.gas, .staticcall,
    .pop, .returndatasize, push0, lit offset, .returndatacopy]
  let ops := copy 0 ++ copy 33 ++ [.stop]
  let img := Stack.image (bytesOf ops)
  let start : Stack.Tracked := { input := Resources.Route.receive.input }
  let some p := Stack.byReply img .interpreted 64 start | throw "missing reply schedule"
  expect "two copies" p.rate 6
  expect "rounded offset" p.offset 2
  unless (Stack.byReply img .interpreted 5 start).isNone do throw "ignored depth"
  for n in [0, 31, 32, 33, 735, 736, 737, 4096] do
    for op in [Evm.Op.«return», .revert] do
      let child := [lit n, push0, op]
      let run ← Transaction.sample "two replies" ops (child := child)
      let events := run.receipt.events
      unless run.receipt.success && (p.eval (words n)).budget.Holds 0 events do
        throw "missed a repeated copy or child debit"
      expect "expanded memory" (events.usage 0).memory (if n = 0 then 0 else words (33 + n))

open Examples.Escrow in
/-- info: .method IEscrow.fund.sig (.replies { fixed := 29053, rate := 3, memory := 4, stack := 12 }) -/
#guard_msgs in
#gas_equation contract IEscrow.fund.sig

open Examples.Airdrop in
/--
info: .method IAirdrop.claim.sig 2 (.replies fun n =>
  { fixed := 30415 + 788 * n, rate := 3, memory := 12 + 8 * n, stack := 31 })
-/
#guard_msgs in
#gas_equation contract IAirdrop.claim.sig for 2

open Examples.Airdrop in
private def sizes : Except String Unit := do
  let image ← Compile.Compilation.create contract true
  let sig := IAirdrop.claim.sig
  let price := fun (n : Nat) => ReplyCost.mk (30_415 + 788 * n) 3 (12 + 8 * n) 0 31
  let check := fun (f : Nat → ReplyCost) (regions points : Nat) =>
    Compile.checkSizes contract image.program .prague sig 2 f .replies .auto 1024 regions points
  let _ ← check price 3 3
  if (check price 2 3).isOk || (check price 3 2).isOk then throw "ignored an analysis limit"
  -- A failure at an interior size must reject the whole equation.
  let a := price 1
  for b in [{ a with fixed := a.fixed - 1 }, { a with rate := 2 },
      { a with memory := 19 }, { a with stack := 30 }] do
    if (check (fun n => if n = 1 then b else price n) 3 3).isOk then
      throw "underpriced claims with one sibling"

/-- error: Cannot resolve the implementation. -/
#guard_msgs in
private def failedLink := certify_equations
  (.error "Cannot resolve the implementation." : Except String Contract)
  [.method Examples.Escrow.IEscrow.fund.sig (.total 1)]

private def frozen : Except String Unit := do
  let escrow ← Examples.Escrow.certified
  let sig := Examples.Escrow.IEscrow.fund.sig
  let a : ReplyCost := { fixed := 29_053, rate := 3, memory := 4, stack := 12 }
  unless (a.eval 1).budget == ⟨.plusCalls 29_068, 4, 12⟩ do throw "one-word payment"
  for b in [{ a with fixed := 29_054 }, { a with rate := 2 }, { a with stack := 11 },
      { a with memory := 3 }] do
    if (Examples.Escrow.contract.certifyEquations [.method sig (.replies b)]).isOk then
      throw "changed a frozen coefficient"
  unless (escrow.equation sig "fund").isOk do throw "missing reply equation"
  let council := Examples.Quorum.contract
  let vote := Examples.Quorum.IApprovals.approveHash.sig
  let sample := Examples.Quorum.approvalCase
  let study := Resources.Frozen.method vote (.cases (.exact 1) sample)
  let tooLow := council.certifyEquations [study (fun _ => ⟨.total 32_398, 9, 35⟩)]
  if tooLow.isOk then throw "underpriced approval"
  let price := fun _ : Nat => Budget.mk (.total 32_399) 9 35
  let _ ← council.certifyEquations [study price]
  for domain in [Resources.Span.exact 0, .between 1 0, .between 1 2] do
    if (council.certifyEquations [.method vote (.cases domain sample) price] (points := 1)).isOk then
      throw "invalid deployment, interval or case limit"

def tests : List Test :=
  [ ⟨"build: deferred estimates agree with separate traversals", estimates⟩,
    ⟨"gas: quantified inputs and independent reply sizes", sizes⟩,
    ⟨"gas: frozen reply and state-dependent equations", frozen⟩,
    ⟨"build: dynamic domain, actual metered costs and code identity", calls⟩,
    ⟨"build: static promotion, ceiling checks and wide inventories", ceilings⟩,
    ⟨"build: repeated copies across word and expansion boundaries", replies⟩ ]

end Tests.Gas.Build
