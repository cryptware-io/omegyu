import Tests.Execution.Branches

/-!
# Check an execution path through an Engine reorganization script

The local consumer validates eagerly whenever the parent is available.
Select a branch by matching its actual reply, including the latest valid
block. Check the observations on that path against the resulting snapshots.
-/

namespace Tests.Execution.Branches

open Lean Omegyu Evm

private def agrees (j : Json) (key expected : String) : Bool :=
  match field j key with
  | .error _ => true
  | .ok v => v == .str expected

private def accepts (moved : Bool) (answer : Response) (j : Json) : Bool :=
  match answer with
  | .failure code => (text j "errorCode").toOption == some (toString code)
  | .syncing => (text j "status").toOption == some "SYNCING" && agrees j "latestValidHash" "null"
  | .valid name build =>
    (text j "status").toOption == some "VALID" && agrees j "latestValidHash" name &&
      agrees j "payloadId" (if build then "nonNull" else "null") &&
      ((field j "headMoved").toOption.all (· == .bool moved))
  | .invalid bad =>
    (text j "status").toOption == some "INVALID" && agrees j "latestValidHash" bad.latest &&
      !bad.reason.isEmpty && agrees j "validationError" "required"

private def describe : Response → String
  | .valid name _ => s!"VALID {name}"
  | .invalid bad => s!"INVALID after {bad.latest} ({bad.reason})"
  | .syncing => "SYNCING"
  | .failure code => toString code

private def select (step : Json) (old : State) (actual : State × Response) :
    Read (State × List Json) := do
  let (next, answer) := actual
  let allowed ← items step "expect"
  let some choice := allowed.find? (accepts (next.head != old.head) answer)
    | throw s!"unexpected {describe answer}, expected {Json.compress (.arr allowed)}"
  let id ← text choice "id"
  let branches ← field step "branches"
  if let .ok branch := field branches id then return (next, (← branch.getArr?).toList)
  return (next, [])

private def checkAccount (w : World) (a : Address) (expected : Json) : Read Unit := do
  let act := w.account a
  for (k, v) in ← expected.getObj? do
    match k with
    | "nonce" => unless act.nonce.toNat == (← nat expected k) do throw "nonce mismatch"
    | "balance" => unless act.balance == (← word expected k) do throw "balance mismatch"
    | "code" => expectBytes "code" act.code (← bytes expected k)
    | "storage" =>
      for (slot, value) in ← v.getObj? do
        let key ← fit 256 (← quantity slot)
        unless (w.sload a key).toNat == (← quantity (← value.getStr?)) do throw "slot mismatch"
    | _ => throw s!"unknown account assertion {k}"

private def checkCanonical (s : State) (j : Json) : Read Unit := do
  let node ← s.node s.head
  let number := node.result.chain.header.number
  for (key, expected) in ← (← field j "blocks").getObj? do
    let n ← quantity key
    let name := if n > number then none else node.path[number - n]?
    unless (name.map Json.str).getD .null == expected do throw s!"canonical mismatch at {n}"

private def checkLogs (s : State) (j : Json) : Read Unit := do
  unless (← text j "fromBlock") == "earliest" && (← text j "toBlock") == "latest" do
    throw "unsupported log range"
  let a ← addr j "address"
  let mut blocks := #[]
  for label in (← s.node s.head).path.reverse do
    for r in (← s.node label).result.records do
      for entry in r.logs do
        if entry.address == a then blocks := blocks.push (Json.str label)
  unless blocks == (← items j "blocks") do throw "log blocks mismatch"

private def step (s : State) (j : Json) : Read (State × List Json) := do
  match ← text j "type" with
  | "newPayload" => return ← select j s (← s.receive (← text j "block"))
  | "forkchoiceUpdated" => return ← select j s (← s.choose j)
  | "getPayload" => return (← s.build j, [])
  | "sendRawTransaction" =>
    let next ← s.submit (← s.transaction (← field j "tx"))
    unless (← items j "expect").contains (.str "accepted") do throw "unexpected submission"
    return (next, [])
  | "assertHead" =>
    unless (← text j "latest") == s.head && agrees j "safe" s.safe &&
        agrees j "finalized" s.finalized do throw s!"wrong forkchoice at {s.head}"
  | "assertCanonical" => checkCanonical s j
  | "assertState" =>
    let label ← text j "at"
    let node ← s.node (if label == "latest" then s.head else label)
    for (key, expected) in ← (← field j "accounts").getObj? do
      checkAccount node.result.chain.world (← address key) expected
  | "assertLogs" => checkLogs s j
  | "assertReceipt" =>
    let block ← s.inclusion (← s.transaction (← field j "tx"))
    unless block == (text j "block").toOption do throw "receipt inclusion mismatch"
  | "assertTxStatus" =>
    let raw ← s.transaction (← field j "tx")
    let block ← s.inclusion raw
    let status := if block.isSome then "included" else if s.pending.contains raw then "pending" else "dropped"
    unless (← items j "expect").contains (.str status) &&
        block == (text j "includedIn").toOption do throw s!"unexpected transaction status {status}"
  | other => throw s!"unsupported Engine step {other}"
  return (s, [])

/-- Each step consumes a distinct JSON object. A branch can only enqueue
its own children. The serialized length bounds the number of steps. -/
private def run : Nat → State → List Json → Read Counts
  | _, s, [] => return s.counts
  | 0, _, _ => throw "invalid script"
  | n + 1, s, j :: rest => do
    let (next, more) ← (step s j).mapError fun why =>
      let kind := (text j "type").toOption.getD "step"
      let target := (text j "head").toOption <|> (text j "block").toOption
      s!"{kind} {target.getD s.head}: {why}"
    run n next (more ++ rest)

def reorg (j : Json) (genesis : Chain) : Read Counts := do
  let s := start genesis (← field j "blocks")
  let script ← field j "steps"
  run script.compress.utf8ByteSize s (← script.getArr?).toList

end Tests.Execution.Branches
