import Tests.Execution.Commitment

/-! Replay a signed transaction on an isolated pre-state and check the consensus outputs. -/

namespace Tests.Execution

open Lean Omegyu Evm

structure Counts where
  executed : Nat := 0
  rejected : Nat := 0
  blocks : Nat := 0
  admitted : Nat := 0
  deriving Inhabited

instance : Add Counts where
  add a b := ⟨a.executed + b.executed, a.rejected + b.rejected, a.blocks + b.blocks, a.admitted + b.admitted⟩

/-- Recover from the signed bytes. A sender supplied by a fixture is an
independent assertion about an admitted transaction. -/
def executeTx (raw : ByteArray) (known : Option Address) (b : Block) (w : World)
    (gasUsed blobUsed : Nat) : Read (Read Result) := do
  match Signed.decode b.chainId.toNat raw with
  | .error why => return .error why
  | .ok t =>
    let sender ← t.recover
    match sender.bind fun a => t.admit a b w gasUsed blobUsed with
    | .error why => return .error why
    | .ok e =>
      if let some a := known then
        unless e.sender = a do throw "recovered sender mismatch"
      let .ok r := Gas.transact Prague.nativeOracle e b w
        | throw "meter rejected an admitted transaction"
      return .ok ⟨t.kind, r.gasUsed, e.blobGas, e.tx.blobHashes, r.success, r.settled⟩

private def checkPost (post : Json) (after : World) : Read Unit := do
  expectBytes "log hash" (Keccak.hash (← encode (logList after.logs))) (← bytes post "logs")
  expectBytes "state root" (← Trie.state after) (← bytes post "hash")

private def checkReceipt (post : Json) (raw : ByteArray) (r : Result) : Read Unit := do
  let receipt ← field post "receipt"
  let gas ← nat receipt "cumulativeGasUsed"
  unless gas = r.gas do throw s!"gas: expected {gas}, got {r.gas}"
  unless (← receipt.getObjValAs? Bool "status") == r.success do throw "receipt status mismatch"
  expectBytes "transaction hash" (Keccak.hash raw) (← bytes receipt "transactionHash")
  expectBytes "receipt" (← r.receipt 0) (← bytes receipt "rlp")
  checkPost post r.after

def stateTest (j : Json) : Read Counts := do
  let env ← environment j
  let before ← field j "pre" >>= world
  let tx ← field j "transaction"
  let sender ← addr tx "sender"
  let posts ← field j "post" >>= (items · "Prague")
  if posts.isEmpty then throw "missing Prague outcomes"
  let mut counts : Counts := {}
  for post in posts do
    let raw ← bytes post "txbytes"
    match ← executeTx raw (some sender) env before 0 0, text post "expectException" with
    | .error why, .ok expected =>
      Signed.rejection expected why
      checkPost post before
      counts := { counts with rejected := counts.rejected + 1 }
    | .error why, _ => throw s!"unexpected rejection {why}"
    | .ok _, .ok expected => throw s!"expected rejection {expected}"
    | .ok r, _ =>
      checkReceipt post raw r
      counts := { counts with executed := counts.executed + 1 }
  return counts

end Tests.Execution
