import Tests.Execution.Block
import Omegyu.Evm.Prague.History
import Tests.Execution.Corpus

/-!
# Applying Prague blocks

The outer error indicates a fixture or harness failure. Only an inner
protocol rejection can satisfy an invalid block expectation. Each transition
starts from the nominated parent, so invalid blocks cannot advance the head.
-/

namespace Tests.Execution

open Lean Omegyu Evm

private def systemCall (b : Block) (w : World) (addr : Address) (data : ByteArray) :
    Read (Option (World × ByteArray)) :=
  (Prague.SystemCall.run Prague.nativeOracle b w addr data).mapError
    fun _ => "no answer to system call"

/-- EIP-6110 assigns exact ABI offsets and lengths to the five byte strings.
The amount and index stay in their original little-endian encoding. -/
private def deposits (logs : Array Log) : Read ByteArray := do
  let mut result := ByteArray.empty
  for event in logs do
    if event.address != 0x00000000219ab540356cbb839cbe05303d7705fa ||
        event.topics.head? != some 0x649bbc62d0e31342afea4e5cd82d4049e7e1ee912fc0889aa790803be39038c5 then
      continue
    let bad := "INVALID_DEPOSIT_EVENT_LAYOUT"
    unless event.data.size == 576 do throw bad
    let mut head := 0
    let mut start := 160
    for n in [48, 32, 8, 96, 8] do
      unless (U256.ofBytes (event.data.extract head (head + 32))).toNat == start &&
          (U256.ofBytes (event.data.extract start (start + 32))).toNat == n do throw bad
      result := result ++ event.data.extract (start + 32) (start + 32 + n)
      head := head + 32
      start := start + 32 + 32 * Gas.words n
  return result

private def requests (b : Block) (w : World) (logs : Array Log) : Read (Read (World × ByteArray)) := do
  let .ok data := deposits logs | return .error "INVALID_DEPOSIT_EVENT_LAYOUT"
  let mut groups : Array ByteArray := #[]
  if !data.isEmpty then groups := groups.push (⟨#[0]⟩ ++ data)
  let mut current := w
  let queues : List (UInt8 × Address) := [
    (1, 0x00000961ef480eb55e80d19ad83579a64c007002),
    (2, 0x0000bbddc7ce488642fb579f8b00f3a590007251)]
  for (kind, addr) in queues do
    let some (after, output) ← systemCall b current addr .empty
      | return .error "SYSTEM_CONTRACT_CALL_FAILED"
    current := after
    if !output.isEmpty then groups := groups.push (⟨#[kind]⟩ ++ output)
  return .ok (current, Payload.requestsHash groups)

structure Record where
  hash : ByteArray
  receipt : ByteArray
  logs : Array Log
  success : Bool

structure Transition where
  chain : Chain
  records : Array Record

def Transition.counts (t : Transition) : Counts :=
  { executed := t.records.size, blocks := 1 }

private structure Effects where
  world : World
  gas : Nat
  blob : Nat
  hashes : Array U256
  records : Array Record
  logs : Array Log
  transactions : Array ByteArray
  requests : ByteArray

private inductive Selection where
  | validate
  | build

/-- A builder skips inadmissible pending transactions. An importer rejects
the entire payload at the same point. Both use the same execution. -/
private def executeBody (c : Chain) (b : Block) (p : Payload) (mode : Selection) :
    Read (Read Effects) := do
  let mut w := c.world
  if let some (next, _) ← systemCall b w 0x000f3df6d732807ef1319fb7b8bb8522d0beac02 p.header.beacon then
    w := next
  -- EIP-2935 runs once, even in a block that carries no transactions.
  w ← (Prague.History.recordParent Prague.nativeOracle
    b w (U256.ofBytes c.header.hash)).mapError fun _ => "no answer to history system call"
  let mut transactions := #[]
  let mut gas := 0
  let mut blob := 0
  let mut hashes := #[]
  let mut records := #[]
  let mut logs := #[]
  for i in [:p.transactions.size] do
    let raw := p.transactions[i]!
    match ← executeTx raw p.senders[i]? b w gas blob with
    | .error why =>
      match mode with
      | .validate => return .error why
      | .build => continue
    | .ok r =>
      transactions := transactions.push raw
      records := records.push (Record.mk (Keccak.hash raw) (← r.receipt gas) r.after.logs r.success)
      gas := gas + r.gas
      blob := blob + r.blob
      hashes := hashes ++ r.hashes.toArray
      logs := logs ++ r.after.logs
      w := { accounts := r.after.accounts }
  for (a, amount) in p.withdrawals do w := w.credit a (← fit 256 amount)
  match ← requests b w logs with
  | .error reason => return .error reason
  | .ok (after, hash) => return .ok ⟨after, gas, blob, hashes, records, logs, transactions, hash⟩

/-- Apply a wire block or Engine payload against the nominated parent. -/
def Chain.apply (c : Chain) (candidate : Read Payload) : Read (Read Transition) := do
  let p ← match candidate with
    | .ok p => pure p
    | .error why => return .error why
  let h := p.header
  let b ← match c.block h with
    | .ok b => pure b
    | .error why => return .error why
  let e ← match ← executeBody c b p .validate with
    | .ok e => pure e
    | .error why => return .error why
  if let some expected := p.hashes then
    if e.hashes != expected then return .error "INVALID_VERSIONED_HASHES"
  if h.blobs > maxBlobGas then return .error "BLOB_GAS_USED_ABOVE_LIMIT"
  if h.blobs != e.blob then return .error "INCORRECT_BLOB_GAS_USED"
  if h.requests != e.requests then return .error "INVALID_REQUESTS"
  if h.used != e.gas then return .error "INVALID_GAS_USED"
  if h.bloom != bloom e.logs then return .error "INVALID_LOG_BLOOM"
  if h.receipts != (← Trie.ordered (e.records.map (·.receipt))) then return .error "INVALID_RECEIPTS_ROOT"
  if h.state != (← c.stateRoot e.world) then return .error "INVALID_STATE_ROOT"
  let history := U256.ofBytes h.hash :: c.history.take 255
  return .ok ⟨{ c with world := e.world, header := h, history }, e.records⟩

/-- Build from attributes and the pending queue. The builder preserves its
parent's gas limit and uses empty extra data. Expected transactions and
commitments are unavailable during construction. -/
def Chain.build (c : Chain) (attrs : Json) (pending : Array ByteArray) : Read Payload := do
  let parent := c.header
  let h := { parent with
    parent := parent.hash, number := parent.number + 1, timestamp := ← nat attrs "timestamp",
    random := ← word attrs "prevRandao", coinbase := ← addr attrs "suggestedFeeRecipient",
    beacon := ← bytes attrs "parentBeaconBlockRoot", basefee := nextFee parent,
    excess := parent.excess + parent.blobs - targetBlobGas }
  let b ← c.block h
  let ws ← Payload.credits attrs
  let .ok e ← executeBody c b ⟨h, pending, #[], ws, none⟩ .build | throw "could not build payload"
  let ready := { h with
    requests := e.requests, used := e.gas, blobs := e.blob, state := ← c.stateRoot e.world, bloom := bloom e.logs,
    receipts := ← Trie.ordered (e.records.map (·.receipt)) }
  let header ← Payload.sealHeader ready e.transactions attrs
  return ⟨header, e.transactions, #[], ws, some e.hashes⟩

private def checkWire (t : Transition) (j : Json) : Read Unit := do
  let header ← field j "blockHeader"
  expectBytes "block hash" t.chain.header.hash (← bytes header "hash")
  if let .ok receipts := items j "receipts" then
    unless receipts.size == t.records.size do throw "receipt count mismatch"
    for expected in receipts, r in t.records do
      expectBytes "receipt" r.receipt (← bytes expected "rlp")
      expectBytes "transaction hash" r.hash (← bytes expected "transactionHash")

private def advance (wire : Bool) (c : Chain) (blocks : Array Json) : Read (Chain × Counts) := do
  let mut head := c
  let mut counts : Counts := {}
  for j in blocks do
    let candidate := if wire then Payload.wire j else Payload.engine j
    let label := if wire then "expectException" else "validationError"
    match ← head.apply candidate, text j label with
    | .ok t, .error _ =>
      if wire then checkWire t j
      head := t.chain
      counts := counts + t.counts
    | .error why, .ok expected =>
      Signed.rejection expected why
      counts := { counts with rejected := counts.rejected + 1 }
    | .ok _, .ok expected => throw s!"expected rejection {expected}"
    | .error why, _ => throw s!"unexpected block rejection {why}"
  return (head, counts)

/-- A shared Engine X allocation is a full parent state. Each diff names
complete replacement accounts and explicit deletions. -/
private def post (j : Json) (base : World) : Read World := do
  if let .ok whole := field j "postState" then return ← world whole
  let mut accounts := base.accounts
  for (key, v) in ← (← field j "postStateDiff").getObj? do
    let a ← address key
    if v == .null then accounts := accounts.erase a
    else accounts := accounts.insert a (← readAccount v)
  return { accounts }

def blockchain (j : Json) (genesis : Chain) (wire : Bool) : Read Counts := do
  let blocks ← items j (if wire then "blocks" else "engineNewPayloads")
  let (head, counts) ← advance wire genesis blocks
  expectBytes "canonical head" head.header.hash (← bytes j "lastblockhash")
  expectBytes "post state" head.header.state (← genesis.stateRoot (← post j genesis.world))
  -- Engine X syncPayloads are P2P announcements. Some point to the
  -- children of invalid leaves and cannot be executed.
  return counts

abbrev Allocations := IO.Ref (Std.TreeMap String Chain)

def initial (c : Case) (j : Json) (cache : Allocations) : IO Chain := do
  let id ← IO.ofExcept (chainId j)
  if let some key := c.allocation then
    if let some chain := (← cache.get).get? key then
      unless chain.chainId == id do throw (IO.userError "chain identifier mismatch")
      return chain
    let alloc ← readJson (corpus / allocPath key)
    let chain ← IO.ofExcept do
      unless (← text alloc "groupHash") == key && (← word alloc "chainId") == id do
        throw "allocation mismatch"
      Payload.genesis (← field alloc "genesis") (← world (← field alloc "pre")) id true
    cache.modify (·.insert key chain)
    return chain
  IO.ofExcept do
    let chain ← Payload.genesis (← field j "genesisBlockHeader") (← world (← field j "pre")) id
    if c.format == .wire then
      let raw ← field j "genesisRLP"
      let block ← Payload.wire (Json.mkObj [("rlp", raw)])
      expectBytes "genesis block hash" block.header.hash chain.header.hash
    return chain

end Tests.Execution
