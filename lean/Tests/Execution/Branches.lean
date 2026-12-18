import Tests.Execution.Transition

/-!
# Eager Engine consumer for Prague reorganization tests

Each validated block keeps its own immutable world and history. Receiving
a payload leaves forkchoice alone. Moving the head updates the pending
queue. The state machine receives no expected replies.
-/

namespace Tests.Execution.Branches

open Lean Omegyu Evm

structure Node where
  result : Transition
  transactions : Array ByteArray
  /-- This block first, genesis last. -/
  path : List String

structure Invalid where
  latest : String
  reason : String

structure State where
  definitions : Json
  valid : Std.TreeMap String Node
  invalid : Std.TreeMap String Invalid := {}
  head : String := "genesis"
  safe : String := "zero"
  finalized : String := "zero"
  pending : Array ByteArray := #[]
  request : Option (String × Json) := none
  built : Std.TreeMap String (String × Payload) := {}
  counts : Counts := {}

def start (genesis : Chain) (definitions : Json) : State :=
  { definitions, valid := ({} : Std.TreeMap String Node).insert "genesis"
      ⟨⟨genesis, #[]⟩, #[], ["genesis"]⟩ }

inductive Response where
  | valid (label : String) (build : Bool := false)
  | invalid (why : Invalid)
  | syncing
  | failure (code : Int)

namespace State

def node (s : State) (name : String) : Read Node :=
  match s.valid.get? name with
  | some n => .ok n
  | none => .error s!"unknown block {name}"

private def definition (s : State) (name : String) : Read (String × Read Payload) := do
  if let some (parent, p) := s.built.get? name then return (parent, .ok p)
  let block ← field s.definitions name
  return (← text block "parent", Payload.engine (← field block "payload"))

def transaction (s : State) (ref : Json) : Read ByteArray := do
  let block ← text ref "block"
  let some index := (← text ref "index").toNat? | throw "bad transaction index"
  let (_, payload) ← s.definition block
  let p ← payload
  let some tx := p.transactions[index]? | throw s!"missing transaction {block}/{index}"
  return tx

def inclusion (s : State) (raw : ByteArray) : Read (Option String) := do
  let hash := Keccak.hash raw
  for name in (← s.node s.head).path do
    if (← s.node name).result.records.any (·.hash == hash) then return some name
  return none

private def reject (s : State) (name : String) (why : Invalid) : State × Response :=
  ({ s with
      invalid := s.invalid.insert name why,
      counts := { s.counts with rejected := s.counts.rejected + 1 } }, .invalid why)

/-- Validate the hash even if the parent has yet to arrive. An invalid
ancestor propagates its last valid ancestor to descendants. -/
def receive (s : State) (name : String) : Read (State × Response) := do
  if s.valid.contains name then return (s, .valid name)
  if let some bad := s.invalid.get? name then return (s, .invalid bad)
  let (parent, candidate) ← s.definition name
  if let .error "INVALID_BLOCK_HASH" := candidate then
    return s.reject name ⟨"null", "incorrect payload hash"⟩
  let p ← candidate
  if let some bad := s.invalid.get? parent then return s.reject name bad
  let some ancestor := s.valid.get? parent | return (s, .syncing)
  match ← ancestor.result.chain.apply (.ok p) with
  | .error why => return s.reject name ⟨parent, why⟩
  | .ok t =>
    let node := Node.mk t p.transactions (name :: ancestor.path)
    return ({ s with valid := s.valid.insert name node, counts := s.counts + t.counts }, .valid name)

/-- Reinsert transactions from detached blocks oldest first. A transaction
included on both branches stays out of the pool. The builder checks nonce,
fees and balance against the selected parent at inclusion time. -/
private def switched (s : State) (old new : Node) : Read (Array ByteArray) := do
  let mut pool := s.pending
  for name in (old.path.takeWhile fun k => !new.path.contains k).reverse do
    for raw in (← s.node name).transactions do
      unless pool.contains raw do pool := pool.push raw
  for name in new.path.takeWhile fun k => !old.path.contains k do
    let txs := (← s.node name).transactions
    pool := pool.filter fun raw => !txs.contains raw
  return pool

def choose (s : State) (step : Json) : Read (State × Response) := do
  unless (← text step "version") == "3" do throw "expected forkchoiceUpdatedV3"
  let head ← text step "head"
  let safe ← text step "safe"
  let final ← text step "finalized"
  if let some bad := s.invalid.get? head then return (s, .invalid bad)
  let some next := s.valid.get? head | return (s, .syncing)
  if let some known := s.valid.get? s.finalized then
    if known.path.tail.contains head then return (s, .valid head)
  if (safe != "zero" && !next.path.contains safe) ||
      (final != "zero" && !next.path.contains final) then return (s, .failure (-38002))
  let pending ← s.switched (← s.node s.head) next
  let applied := { s with head, safe, finalized := final, pending, request := none }
  let .ok attrs := field step "payloadAttributes" | return (applied, .valid head)
  if (← nat attrs "timestamp") ≤ next.result.chain.header.timestamp then
    return (applied, .failure (-38003))
  return ({ applied with request := some (head, attrs) }, .valid head true)

def build (s : State) (step : Json) : Read State := do
  let some (name, attrs) := s.request | throw "no pending payload request"
  unless (← text step "version") == "4" && (← text step "parent") == name do
    throw "wrong builder parent or version"
  let block ← (← s.node name).result.chain.build attrs s.pending
  for ref in ← items step "transactionsInclude" do
    unless block.transactions.contains (← s.transaction ref) do throw "missing pending transaction"
  for ref in ← items step "transactionsExclude" do
    if block.transactions.contains (← s.transaction ref) then throw "excluded transaction included"
  let label ← text step "bind"
  return { s with built := s.built.insert label (name, block), request := none }

def submit (s : State) (raw : ByteArray) : Read State := do
  let parent := (← s.node s.head).result.chain
  let tx ← Signed.decode parent.chainId.toNat raw
  let sender ← (← tx.recover)
  let h := parent.header
  let excess := h.excess + h.blobs - targetBlobGas
  let b : Block := {
    chainId := parent.chainId, basefee := ← fit 256 (nextFee h), gasLimit := ← fit 256 h.limit,
    blobbasefee := ← blobFee excess }
  let _ ← tx.admit sender b parent.world 0 0
  if s.pending.contains raw then throw "duplicate pending transaction"
  return { s with pending := s.pending.push raw }

end State
end Tests.Execution.Branches
