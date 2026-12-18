import Tests.Execution.State

/-!
# Prague block inputs

Both RLP blocks and Engine V4 payloads feed one transition. Engine payloads
omit trie roots for transactions and withdrawals. Derive them from the body
before checking the advertised block hash.
-/

namespace Tests.Execution

open Lean Omegyu Evm

structure Header where
  hash : ByteArray
  parent : ByteArray
  state : ByteArray
  receipts : ByteArray
  bloom : ByteArray
  beacon : ByteArray
  requests : ByteArray
  number : Nat
  timestamp : Nat
  limit : Nat
  used : Nat
  basefee : Nat
  blobs : Nat
  excess : Nat
  random : U256
  coinbase : Address

structure Chain where
  header : Header
  history : List U256
  world : World
  chainId : U256
  snapshot : Option Trie.Snapshot := none

def Chain.stateRoot (c : Chain) (w : World) : Read ByteArray :=
  match c.snapshot with
  | none => Trie.state w
  | some s => s.state w

structure Payload where
  header : Header
  transactions : Array ByteArray
  senders : Array Address
  withdrawals : List (Address × Nat)
  hashes : Option (Array U256)

namespace Payload

/-- EIP-7685 commits to each nonempty typed request in order. -/
def requestsHash (requests : Array ByteArray) : ByteArray :=
  Digest.sha256 (requests.foldl (fun bs request => bs ++ Digest.sha256 request) .empty)

/-- Canonical post-merge header encoding. Transaction and withdrawal
roots come from decoded bodies or the genesis allocation fixture. -/
def headerHash (h : Header) (txRoot withdrawals extra : ByteArray) : Read ByteArray := do
  let fields := Rlp.list [
    .binary h.parent, .binary (Keccak.hash ⟨#[0xc0]⟩), .binary (addrBytes h.coinbase), .binary h.state,
    .binary txRoot, .binary h.receipts, .binary h.bloom, .uint 0, .uint h.number,
    .uint h.limit, .uint h.used, .uint h.timestamp, .binary extra, .binary h.random.toBytes,
    .binary ⟨Array.replicate 8 0⟩, .uint h.basefee, .binary withdrawals,
    .uint h.blobs, .uint h.excess, .binary h.beacon, .binary h.requests ]
  return Keccak.hash (← encode fields)

def genesis (j : Json) (pre : World) (id : U256) (shared := false) : Read Chain := do
  let hash ← bytes j "hash"
  let header : Header := {
    hash, parent := ← bytes j "parentHash", state := ← bytes j "stateRoot",
    receipts := ← bytes j "receiptTrie", bloom := ← bytes j "bloom",
    requests := ← bytes j "requestsHash",
    beacon := ← bytes j "parentBeaconBlockRoot", number := ← nat j "number",
    timestamp := ← nat j "timestamp", limit := ← nat j "gasLimit", used := ← nat j "gasUsed",
    basefee := ← nat j "baseFeePerGas", blobs := ← nat j "blobGasUsed",
    excess := ← nat j "excessBlobGas", random := ← word j "mixHash", coinbase := ← addr j "coinbase" }
  let calculated ← headerHash header (← bytes j "transactionsTrie") (← bytes j "withdrawalsRoot")
    (← bytes j "extraData")
  expectBytes "genesis hash" calculated hash
  let cache ← if shared then some <$> Trie.snapshot pre else pure none
  let root ← match cache with
    | some s => pure s.root
    | none => Trie.state pre
  expectBytes "genesis state root" root header.state
  return ⟨header, [U256.ofBytes hash], pre, id, cache⟩

private def malformed := "RLP_STRUCTURES_ENCODING"

private def fixed (x : Rlp) (size : Nat) : Read ByteArray := do
  let some bs := x.asBytes? | throw malformed
  unless bs.size = size do throw malformed
  return bs

private def n (x : Rlp) (bits : Nat := 64) : Read Nat := do
  let some v := x.asNat? | throw malformed
  unless v < 2 ^ bits do throw malformed
  return v

private def coin (x : Rlp) : Read Address := do
  return Address.ofWord (U256.ofBytes (← fixed x 20))

private def withdrawal (x : Rlp) : Read (Address × Nat) := do
  let .list [i, v, a, amount] := x | throw malformed
  let _ ← n i
  let _ ← n v
  return (← coin a, (← n amount) * 10 ^ 9)

private def transaction (x : Rlp) : Read ByteArray :=
  match x with
  | .bytes bs => pure bs.toByteArray
  | .list _ => encode x

private def ommers := Keccak.hash ⟨#[0xc0]⟩

private def make (fields : Rlp) (txs : Array ByteArray) (ws : List Rlp)
    (senders : Array Address) (hashes : Option (Array U256)) : Read Payload := do
  let .list [parent, uncles, miner, state, txRoot, receipts, logs, difficulty,
    number, limit, gas, time, extra, random, nonce, fee, wRoot, used, excess, beacon, requests] := fields
    | throw malformed
  let some data := extra.asBytes? | throw malformed
  unless data.size ≤ 32 && (← n difficulty) == 0 && (← fixed uncles 32) == ommers &&
      U256.ofBytes (← fixed nonce 8) == 0 do throw malformed
  if hashes.isNone then
    unless (← fixed txRoot 32) == (← Trie.ordered txs) do throw "INVALID_TRANSACTIONS_ROOT"
    unless (← fixed wRoot 32) == (← Trie.ordered (← ws.toArray.mapM encode)) do
      throw "INVALID_WITHDRAWALS_ROOT"
  let header : Header := {
    hash := Keccak.hash (← encode fields), parent := ← fixed parent 32,
    state := ← fixed state 32, receipts := ← fixed receipts 32, bloom := ← fixed logs 256,
    requests := ← fixed requests 32,
    beacon := ← fixed beacon 32, number := ← n number, timestamp := ← n time,
    limit := ← n limit, used := ← n gas, basefee := ← n fee 256, blobs := ← n used,
    excess := ← n excess, random := U256.ofBytes (← fixed random 32), coinbase := ← coin miner }
  return ⟨header, txs, senders, ← ws.mapM withdrawal, hashes⟩

/-- Decode the actual block wire, including the typed transaction wrapper.
The JSON transaction summaries supply only the recovered senders. -/
def wire (j : Json) : Read Payload := do
  let raw ← bytes j "rlp"
  let some (.list [fields, .list txs, .list [], .list ws]) := Rlp.decode raw.data.toList
    | throw malformed
  let decoded := (field j "rlp_decoded").toOption.getD j
  let senders ← ((items decoded "transactions").toOption.getD #[]).mapM (addr · "sender")
  make fields (← txs.toArray.mapM transaction) ws senders none

private def readWithdrawal (j : Json) : Read Rlp := do
  return .list [.uint (← nat j "index"), .uint (← nat j "validatorIndex"),
    .binary (← bytes j "address"), .uint (← nat j "amount")]

def engine (j : Json) : Read Payload := do
  unless (← text j "newPayloadVersion") == "4" do throw "expected Engine V4"
  let [p, .arr versions, root, .arr requests] := (← items j "params").toList | throw "invalid payload params"
  let requests ← requests.mapM fun r => r.getStr? >>= hex
  let mut previous := none
  for r in requests do
    if r.size ≤ 1 || previous.any (· ≥ r[0]!) then throw "INVALID_REQUESTS"
    previous := some r[0]!
  let txs ← (← items p "transactions").mapM fun t => t.getStr? >>= hex
  let ws ← (← items p "withdrawals").mapM readWithdrawal
  let hashes ← versions.mapM fun h => do fit 256 (← quantity (← h.getStr?))
  let bin (s : String) := Rlp.binary <$> bytes p s
  let num (s : String) := Rlp.uint <$> nat p s
  let fields := Rlp.list [← bin "parentHash", .binary ommers, ← bin "feeRecipient",
    ← bin "stateRoot", .binary (← Trie.ordered txs), ← bin "receiptsRoot", ← bin "logsBloom",
    .uint 0, ← num "blockNumber", ← num "gasLimit", ← num "gasUsed", ← num "timestamp",
    ← bin "extraData", ← bin "prevRandao", .binary ⟨Array.replicate 8 0⟩, ← num "baseFeePerGas",
    .binary (← Trie.ordered (← ws.mapM encode)), ← num "blobGasUsed", ← num "excessBlobGas",
    .binary (← hex (← root.getStr?)), .binary (requestsHash requests)]
  let data ← make fields txs ws.toList #[] (some hashes)
  unless data.header.hash == (← bytes p "blockHash") do throw "INVALID_BLOCK_HASH"
  return data

def credits (attrs : Json) : Read (List (Address × Nat)) := do
  let ws ← items attrs "withdrawals"
  ws.toList.mapM fun j => readWithdrawal j >>= withdrawal

def sealHeader (h : Header) (txs : Array ByteArray) (attrs : Json) : Read Header := do
  let ws ← (← items attrs "withdrawals").mapM fun j => readWithdrawal j >>= encode
  let hash ← headerHash h (← Trie.ordered txs) (← Trie.ordered ws) .empty
  return { h with hash }

end Payload

def nextFee (p : Header) : Nat :=
  let target := p.limit / 2
  if p.used > target then p.basefee + max 1 (p.basefee * (p.used - target) / target / 8)
  else p.basefee - p.basefee * (target - p.used) / target / 8

def Chain.block (c : Chain) (h : Header) : Read Block := do
  let p := c.header
  unless h.parent == p.hash do throw "INVALID_PARENT_HASH"
  unless h.number == p.number + 1 do throw "INVALID_NUMBER"
  unless h.timestamp > p.timestamp do throw "INVALID_TIMESTAMP"
  unless h.limit ≥ 5000 && h.limit < 2 ^ 63 &&
      max h.limit p.limit - min h.limit p.limit < p.limit / 1024 do throw "INVALID_GASLIMIT"
  unless h.basefee == nextFee p do throw "INVALID_BASEFEE_PER_GAS"
  unless h.excess == p.excess + p.blobs - targetBlobGas do throw "INCORRECT_EXCESS_BLOB_GAS"
  return {
    chainId := c.chainId, history := c.history, coinbase := h.coinbase, prevrandao := h.random,
    number := ← fit 256 h.number, timestamp := ← fit 256 h.timestamp, gasLimit := ← fit 256 h.limit,
    basefee := ← fit 256 h.basefee, blobbasefee := ← blobFee h.excess }

end Tests.Execution
