import Tests.Gas.WrappedImage
import Tests.Gas.Transaction
import Tests.Gas.External
import Omegyu.Compile.Resources.Children
import Omegyu.Compile.Law.Sound.History

/-!
# Caller and child costs

The same limits apply with interpreted children and with a trusted
external price. A reverting child still consumes gas. The measured
scenarios below are regression tests for the declarations.
-/

namespace Tests.Gas.Bounds

open Omegyu Evm Evm.Gas Examples.Wrapped

-- Anonymous examples let Lean check the diagnostics without compiling
-- error-recovery terms into the native test runner.
/--
error: could not synthesize default value for field 'evidence' of 'Omegyu.Contract.Budgets' using tactics
---
error: deposit(): cannot certify resource limits
  declared: gas 0 total, memory 2, stack 6
  inferred: gas 24032 total, 24032 local, memory 2, stack 6
-/
#guard_msgs in
example : contract.Budgets where
  rules := budgets.rules.map fun rule =>
    if rule.route == .method IWrapped.deposit.sig then
      { rule with budget := { rule.budget with gas := .total 0 } }
    else rule

/--
error: deposit(): cannot certify resource limits
  declared: gas 0 total, memory 2, stack 6
  inferred: gas 24032 total, 24032 local, memory 2, stack 6
-/
#guard_msgs in
example := certify_contract contract [.method IWrapped.deposit.sig (.total 0)]

/-- error: Duplicate resource limit for the same entrypoint. -/
#guard_msgs in
example := certify_contract contract [.receive {}, .receive {}]

/-- error: balanceOf(address): resource analysis inconclusive. Check the analysis depth and input bounds. -/
#guard_msgs in
example := certify_contract contract (fuel := 1)

theorem exact_memory : Memory.capacity 20_000 = 2522 := by
  apply Nat.le_antisymm
  · exact Memory.capacity_le.mpr (by decide)
  · exact Memory.affordable.mpr (by decide)

theorem omitted : Contract.ResourcePlan.check contract budgets.rules.tail = none := by decide +kernel

theorem duplicate : Contract.ResourcePlan.check contract (budgets.rules ++ budgets.rules) = none := by
  decide +kernel

/-- With an arbitrary child bill the local cost stays fixed. -/
theorem caller (x : Nat) :
    ((transact (External.charge x) External.tx {} External.world).toOption.map
      (fun r => r.own)) = some ⟨2616, 7, 0⟩ := by
  kernel_rfl

/-- info: .method IWrapped.deposit.sig (.total 24032) -/
#guard_msgs in
#gas_equation contract IWrapped.deposit.sig

private def equations : Except String Unit := do
  let q ← contract.certifyEquations [.method IWrapped.deposit.sig (.total 24_100)]
  let .inspected estimate := q.method IWrapped.deposit.sig () | throw "unresolved deposit"
  expect "checked deposit" estimate.localGas 24_032
  let sig := IWrapped.deposit.sig
  for caps in [[Resources.Frozen.method (c := contract) sig (.total 24_031)],
      [.method sig (.limits { memory := 1 })],
      [.method {sig with name := "missing"} (.limits {})],
      [.method sig (.limits {}), .method sig (.limits {})],
      [.method sig (.memory { fixed := 1 })], [.method sig (.replies { fixed := 1 })]] do
    if (contract.certifyEquations caps).isOk then throw "invalid frozen equation"
  if (contract.certifyEquations [.method sig (.total 24_100)] (fuel := 0)).isOk then
    throw "a metered fallback discharged a declared ceiling"

private def inferred : Except String Unit := do
  let certified ← Examples.Wrapped.certified
  let auto ← contract.certify
  let provider : Evm.Gas.Precompile.Host := fun _ _ => none
  let specialized := auto.forCalls (.precompiles provider)
  let pinned ← contract.certify (calls := .precompiles provider)
  unless specialized.build.report.items == pinned.build.report.items &&
      specialized.creation.cost == pinned.creation.cost &&
      specialized.deployment == pinned.deployment do throw "provider changed the certified inventory"
  unless certified.plan.rules == budgets.rules &&
      certified.build.program.runtime == budgets.evidence.program.runtime &&
      certified.build.program.creation == budgets.evidence.program.creation do
    throw "literal certificate and build disagree"
  unless auto.deployment == ⟨.total 117_945, 19, 3⟩ do throw "creation cost omitted deposit"
  unless auto.plan.rules.map (·.route) == Resources.routes contract do throw "incomplete table"
  for (rule, estimate) in auto.build.report.items do
    unless rule.budget == estimate.budget do throw "weakened default bound"
  let balance := IWrapped.balanceOf.sig
  let partialCaps : List Resources.Cap := [
    .receive { stack := 6 }, .method balance { gas := .total 3000, memory := 4 },
    .deploy (.total 118_000), .short (.total 42), .unknown (.total 141) ]
  let custom ← contract.certify partialCaps (fuel := 256)
  unless custom.deployment == ⟨.total 118_000, 19, 3⟩ &&
      custom.plan.rules.contains (.method balance ⟨.total 3000, 4, 5⟩) &&
      custom.plan.rules.contains (.receive ⟨.total 23_971, 2, 6⟩) do
    throw "failed to merge explicit and inferred fields"
  for cap in [Resources.Cap.short (.total 41), .unknown (.total 140), .deploy (.total 117_944), .deploy { stack := 2 },
      .method balance { memory := 1 }, .receive { stack := 4 },
      .method IWrapped.withdraw.sig (.plusCalls 60_709),
      .method IWrapped.withdraw.sig (.total 80_709)] do
    if (contract.certify [cap]).isOk then throw "accepted an insufficient bound"

private def check : Except String Unit := do
  let build ← budgets.compile
  let deployment := build.program
  let computed ← Contract.Budgets.check contract budgets.rules
  unless computed.evidence.program.runtime == deployment.runtime do
    throw "computed table certified another image"
  let invalid := budgets.rules.map fun r => { r with budget := { r.budget with stack := 0 } }
  if (Contract.Budgets.check contract invalid).isOk then throw "accepted a zero stack"
  let changed := { computed.evidence.program with creation := ByteArray.empty }
  let stale : contract.Budgets :=
    { computed with evidence := ⟨changed, computed.evidence.verified⟩ }
  if stale.compile.isOk then throw "accepted a different creation program"
  let model := Compile.inspector contract deployment .interpreted
  let profile := model.profile
  unless profile.map Prod.fst == Resources.routes contract do throw "profile inventory"
  unless (model.profile 1).all (·.2.isNone) do throw "accepted incomplete profile"
  let partialResults := model.profile 50
  unless partialResults.any (·.2.isSome) && partialResults.any (·.2.isNone) do
    throw "expected independent results for short and long paths"
  for (rule, estimate) in build.report.items do
    unless (rule.route, some estimate) ∈ profile do throw "profile disagrees with certificate"
    let some total := estimate.totalGas | throw "missing grant ceiling"
    let mut strict := { rule with budget := { estimate.budget with gas := .total (total - 1) } }
    if (model.verifyRules 1024 [strict]).isOk then
      throw "accepted a smaller total"
    strict := { rule with budget := { estimate.budget with memory := estimate.memory - 1 } }
    if estimate.memory > 0 && (model.verifyRules 1024 [strict]).isOk then
      throw "accepted a smaller allocation"
    strict := { rule with budget := { estimate.budget with stack := estimate.stack - 1 } }
    if (model.verifyRules 1024 [strict]).isOk then
      throw "accepted a smaller stack"
    if rule.route == .method IWrapped.withdraw.sig then
      expect "capped external gas" estimate.calls (some 20_000)
      expect "bounded local error" estimate.memory 3
      unless (model.verifyRules 1024 [{ rule with budget := { rule.budget with
          gas := .total 83_000 } }]).isOk do throw "absolute limit rejected"
  if (model.verify budgets.toResourcePlan 1).isOk then throw "accepted incomplete search"
  let some outcomes := model.byExit (.method IWrapped.withdraw.sig) | throw "no exit report"
  expect "paid" ((outcomes .returned).bind Estimate.totalGas) (some 80_707)
  expect "refused" ((outcomes .reverted).bind Estimate.totalGas) (some 79_220)
  expect "exceptional" ((outcomes .failed).bind Estimate.totalGas) (some 80_710)
  let first ← Transaction.run Transaction.initial (Transaction.tx none deployment.creation)
  unless first.success do throw "deployment failed"
  let mut world := first.settled
  for (key, data, value) in [
      (Resources.Route.method IWrapped.balanceOf.sig,
        (Omegyu.Request.method IWrapped.balanceOf.sig [Transaction.sender.toWord]).data, 0),
      (.method IWrapped.totalSupply.sig, (Omegyu.Request.method IWrapped.totalSupply.sig []).data, 0),
      (.method IWrapped.deposit.sig, (Omegyu.Request.method IWrapped.deposit.sig []).data, 1000),
      (.receive, ByteArray.empty, 1000),
      (.method IWrapped.withdraw.sig, (Omegyu.Request.method IWrapped.withdraw.sig [500]).data, 0)] do
    let some rule := budgets.rules.find? (·.route == key) | throw "unlisted entry"
    let t := { Transaction.tx (some first.target) data with value }
    let r ← Transaction.run world t
    unless r.success && decide (rule.budget.Holds 0 r.events) do
      throw s!"entry {repr key}, usage {repr r.own}"
    world := r.settled

/-- Feed each receipt's settled world to the interpreter and each DSL
result to the next invocation. The failed withdrawal cannot erase the
first deposit. The paid view must roll the incoming value back too. -/
def wrappedHistory : Except String (List Transaction.Sample) := do
  let certified ← Examples.Wrapped.certified
  let build := certified.build
  let init := certified.creation
  expect "certified creation work" init.cost.totalGas (some 145)
  let base := Transaction.tx none build.program.creation
  let gas := base.intrinsic .prague + init.budget.gas.eval 0
  let t := { base with gas }
  let first ← Transaction.run Transaction.initial t
  let target := first.target
  let .enter _ start := (t.prepaid {} Transaction.initial).beginCreation t.sender target t.value
    | throw "no constructor entry"
  let .ok created := contract.deploy (Compile.invocation t {} target {}) .empty
    ((Compile.Outside.balances target start).state (fun _ => 0) [])
    | throw "DSL creation failed"
  unless first.success do throw "metered creation failed"
  let balance := (Omegyu.Request.method IWrapped.balanceOf.sig [t.sender.toWord]).data
  let mut world := first.settled
  let mut storage := created.storage
  let mut samples : Array Transaction.Sample := #[{ name := "deploy", input := t, receipt := first }]
  for (label, key, data, value, success) in [
      ("deposit", Resources.Route.method IWrapped.deposit.sig,
        (Omegyu.Request.method IWrapped.deposit.sig []).data, 1000, true),
      ("overdraw", .method IWrapped.withdraw.sig,
        (Omegyu.Request.method IWrapped.withdraw.sig [1001]).data, 0, false),
      ("paid view", .method IWrapped.balanceOf.sig, balance, 50, false),
      ("receive", .receive, ByteArray.empty, 10, true),
      ("balanceOf", .method IWrapped.balanceOf.sig, balance, 0, true),
      ("totalSupply", .method IWrapped.totalSupply.sig,
        (Omegyu.Request.method IWrapped.totalSupply.sig []).data, 0, true)] do
    let rule := (certified.plan.ruleFor data).val
    unless rule.route == key do throw "wrong route"
    let tx := { Transaction.tx (some target) data with value }
    let r ← Transaction.run world tx
    let call : Compile.Lifetime.Call target :=
      ⟨{}, tx, r, .balances target r.entered, {}⟩
    expect "transaction status" r.success success
    match call.source contract created.immutables storage, r.answer.result.visible with
    | .ok (bytes, _), .returned actual =>
      unless actual == bytes do throw "return mismatch"
      if data == balance || key == .method IWrapped.totalSupply.sig then
        expect "remaining credit" (U256.ofBytes bytes).toNat 1010
    | .error e, .reverted actual =>
      unless actual == e.data do throw "revert mismatch"
    | _, _ => throw "exit mismatch"
    samples := samples.push { name := label, input := tx, receipt := r }
    storage := call.next contract created.immutables storage
    world := r.settled
    unless (world.account target).code == build.program.runtime do throw "lost installed code"
  expect "final reserve" (world.account target).balance.toNat 1010
  for (label, limit, value) in [("one gas short", gas - 1, 0), ("paid creation", gas, 1)] do
    let tx := { base with gas := limit, value }
    let r ← Transaction.run world tx
    if r.success then throw "unexpected installation"
    samples := samples.push { name := label, input := tx, receipt := r }
    world := r.settled
  return samples.toList

namespace Outgoing

open Omegyu.Dsl

/-- Two typed calls to a runtime address. The child can use both grants.
The control leaves gas forwarding to the EVM. -/
structure ICalls where
  run (dest : Address) (amount : U256) : Call Unit
  plain (dest : Address) : Call Unit
  deriving Interface

def impl : ICalls.Impl where
  run dest amount := do
    let wallet : IWrapped.Handle _ := ⟨dest⟩
    wallet.withdraw amount (gas := .request 30_000)
    (wallet.paying amount).deposit (gas := .withStipend 20_000)
  plain dest := do
    let wallet : IWrapped.Handle _ := ⟨dest⟩
    wallet.deposit

def c : Contract := impl.module.deployed "Calls"

def capped : Except String Unit := do
  if (c.certify [.method IWrapped.deposit.sig {}]).isOk then throw "uninstalled method"
  if (c.certify [.receive {}]).isOk then throw "nonexistent receiver"
  let certified ← c.certify
  let some rule := certified.plan.rules.find? (·.route == .method ICalls.plain.sig)
    | throw "inferred table omitted plain"
  let .plusCalls _ := rule.budget.gas | throw "unbounded child got a total"
  let p ← Compile.compile c
  let model := Compile.inspector c p .interpreted
  let some pair := model.infer 256 (.method ICalls.run.sig) | throw "unresolved capped calls"
  let some plain := model.infer 256 (.method ICalls.plain.sig) | throw "unresolved control"
  expect "two child grants" pair.calls (some 50_000)
  let goal : Budget := { gas := .total 129_805, memory := 3225, stack := 10 }
  expect "warm target after EXTCODESIZE" pair.totalGas (some 129_805)
  unless pair.invokes && pair.permits goal do throw "combined budget rejected"
  if plain.permits goal then throw "accepted uncapped control"

private def initWallet : Action [Address] Unit := fun target => do
  let wallet : IWrapped.Handle _ := ⟨target⟩
  wallet.deposit (gas := .request 30_000)

/-- The constructor's caller budget includes code deposit just once,
even when a child spends less than its grant. -/
def deployment : Except String Unit := do
  let program := impl.module.deployed "WithChild" initWallet
  let auto ← program.certify
  let body := auto.creation.cost
  expect "child limit" body.calls (some 30_000)
  let localGas := body.localGas + Compile.Deployment.deposit program auto.build.program
  unless auto.deployment.gas == .total (localGas + 30_000) do throw "missing child grant"
  let chosen ← program.certify [.deploy (.plusCalls localGas)]
  unless chosen.creation.budget.gas == .plusCalls localGas do throw "lost additive budget"
  if (program.certify [.deploy (.plusCalls (localGas - 1))]).isOk then
    throw "accepted insufficient local allowance"
  let world := Transaction.initial.installCode 22 (Tests.Machine.bytesOf [Tests.Machine.push0, .pop, .stop])
  let base := Transaction.tx none (chosen.build.program.creation ++ (22 : Address).toWord.toBytes)
  let t := { base with gas := base.intrinsic .prague + localGas + 4 }
  let r ← Transaction.run world t
  unless r.success do throw "funded constructor with a child failed"
  expect "child bill without code deposit" (Compile.Deployment.otherGas r) 4
  let peaks := r.events.usage 0
  let budget := chosen.creation.budget
  unless r.events.gross ≤ budget.gas.eval (Compile.Deployment.otherGas r) &&
      peaks.memory ≤ budget.memory && peaks.stack ≤ budget.stack do throw "deployment over budget"

end Outgoing

/-- Exercise each side of the length split and distinguish a recognized
selector with missing arguments from an unassigned selector. -/
private def dispatch : Except String Unit := do
  for program in [contract, Outgoing.c] do
    let built ← program.certify
    let deployed ← Transaction.run Transaction.initial (Transaction.tx none built.build.program.creation)
    unless deployed.success do throw "installation failed"
    let missing := (Omegyu.Request.method IWrapped.balanceOf.sig []).data
    let inputs : List ByteArray := [.empty, ⟨#[1]⟩, ⟨#[2, 3]⟩, ⟨#[4, 5, 6]⟩,
      ⟨#[0, 0, 0, 0]⟩, ⟨#[255, 255, 255, 255, 7]⟩, missing]
    for data in inputs do
      let rule := (built.plan.ruleFor data).val
      let t := Transaction.tx (some deployed.target) data
      let receipt ← Transaction.run deployed.settled t
      unless decide (rule.budget.Holds 0 receipt.events) do throw "uncovered dispatch"
      if data.size == 0 && program.receive.isSome then
        unless rule.route == .receive && receipt.success do throw "lost receiver"
      else
        let .reverted bytes := receipt.answer.result | throw "expected ordinary refusal"
        unless bytes.size == 0 do throw "unexpected refusal payload"
        if data == missing && program.receive.isSome then
          unless rule.route == .method IWrapped.balanceOf.sig do throw "lost method selector"
        else
          unless rule.route.refused && rule.budget.memory == 0 && rule.budget.gas.eval 0 < 150 do
            throw "refusal budget included a handler"
    if (Contract.ResourcePlan.check program (built.plan.rules.filter (!·.route.refused))).isSome then
      throw "accepted a partial dispatch table"

private def breakdown : Except String Unit := do
  let samples ← Transaction.nested
  let some s := samples.find? (·.name == "child-fault") | throw "missing case"
  let r := s.receipt
  expect "child spent gas" (decide (r.otherGas > 0)) true
  expect "local CALL" r.own.gas 2613
  let localOnly : Budget := { gas := .plusCalls 2613, memory := 0, stack := 6 }
  let allIn := { localOnly with gas := .total 2613 }
  expect "local accepted" (decide (localOnly.Holds 0 r.events)) true
  expect "total rejected" (decide (allIn.Holds 0 r.events)) false
  expect "local rejected" (decide (({localOnly with gas := .plusCalls 2612} : Budget).Holds 0 r.events)) false

/-- A static caller cannot observe an SSTORE, a log or a value transfer
through a certified path. A zero-value CALL remains legal. -/
theorem static_effects :
    let input : Stack.Input := { allowStatic := true }
    (Stack.change input 0 [] .sstore).isNone ∧
    (Stack.change input 0 [] .tstore).isNone ∧
    (Stack.change input 0 [] (.log 0)).isNone ∧
    (Stack.change input 0 [.any, .any, .const 1] .call).isNone ∧
    (Stack.change input 0 [.any, .any, .const 0] .call).isSome := by decide +kernel

private def viewChild : Except String Unit := do
  let built ← Examples.Wrapped.certified
  let sig := IWrapped.totalSupply.sig
  let input := (Omegyu.Request.method sig []).data
  let rule := (built.plan.ruleFor input).val
  unless rule.route.input.allowStatic do throw "missing static certificate"
  let .total cap := rule.budget.gas | throw "unexpected outgoing call"
  let callee : Address := 42
  let w := (Transaction.initial.installCode callee built.build.program.runtime).credit callee 711
  for grant in [cap, 0] do
    let ops : List Op := [
      .pushWord (selector sig.name sig.params), .push 0 0, .mstore,
      .push 1 32, .push 0 0, .push 1 4, .push 1 28, .pushWord callee.toWord, Machine.lit grant,
      .staticcall, .push 1 32, .mstore, .push 1 64, .push 0 0, .return]
    let code := Machine.bytesOf ops
    let world := w.installCode Transaction.target code
    let t := Transaction.tx (some Transaction.target)
    let r ← Transaction.run world t
    let .returned bs := r.answer.result.visible | throw "parent failed"
    let .returned ref := (Evm.execute 1000 {} (t.message Transaction.target code)
      r.entered .unbounded).outcome | throw "reference parent failed"
    unless ref == wordBytes [711, 1] && (bs == ref) == (grant == cap) do
      throw "wrong funded or underfunded STATICCALL observation"

def tests : List Test :=
  [ ⟨"gas bounds: frozen equations enforce declared limits", equations⟩,
    ⟨"gas bounds: funded and short static grants", viewChild⟩,
    ⟨"gas bounds: inferred deployment and public routes", inferred⟩,
    ⟨"gas bounds: Wrapped declarations", check⟩,
    ⟨"gas bounds: complete dispatch with and without a receiver", dispatch⟩,
    ⟨"gas bounds: Wrapped creation, reverts and subsequent calls", discard wrappedHistory⟩,
    ⟨"gas bounds: capped typed calls", Outgoing.capped⟩,
    ⟨"gas bounds: additive constructor with a capped child", Outgoing.deployment⟩,
    ⟨"gas bounds: interpreted child fault", breakdown⟩ ]

end Tests.Gas.Bounds
