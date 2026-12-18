import Tests.Execution.Input

/-!
# Reading signed transactions

Legacy and typed envelopes share canonical RLP field readers. Keep a
failure to obtain a cryptographic answer separate from protocol rejection.
-/

namespace Tests.Execution

open Lean Omegyu Evm Gas

namespace Signed

private def asBytes (x : Rlp) : Read ByteArray :=
  match x.asBytes? with
  | some bs => .ok bs
  | none => .error "RLP_INVALID_DATA"

private def fixed (width : Nat) (x : Rlp) : Read U256 := do
  let bs ← asBytes x
  unless bs.size = width do throw "RLP_INVALID_DATA"
  return U256.ofBytes bs

private def integer (x : Rlp) (bits : Nat := 256) : Read Nat := do
  let some n := x.asNat? | throw "RLP_INVALID_DATA"
  if n ≥ 2 ^ bits then throw "RLP_INVALID_DATA"
  return n

private def destination (x : Rlp) : Read (Option Address) := do
  let bs ← asBytes x
  if bs.isEmpty then return none
  if bs.size < 20 then throw "ADDRESS_TOO_SHORT"
  if bs.size > 20 then throw "ADDRESS_TOO_LONG"
  return some (Address.ofWord (U256.ofBytes bs))

private def accessEntry : Rlp → Read (Address × List U256)
  | .list [a, .list keys] => do
    return (Address.ofWord (← fixed 20 a), ← keys.mapM (fixed 32))
  | _ => throw "RLP_INVALID_DATA"

structure Fees where
  cap : Nat
  priority : Nat
  blobCap : Option Nat := none

structure Fields where
  nonce : Nat
  gas : Nat
  to : Option Address
  value : U256
  data : ByteArray
  fees : Fees
  access : AccessList := []
  blobs : List U256 := []
  authorizations : List (Option Authorization) := []

private def fields (nonce gas to value data : Rlp) (fees : Fees)
    (access blobs : List Rlp := []) : Read Fields := do
  let some amount := value.asNat? | throw "RLP_INVALID_VALUE"
  if amount ≥ 2 ^ 256 then throw "VALUE_OVERFLOW"
  return {
    nonce := ← integer nonce, gas := ← integer gas 64, to := ← destination to,
    value := ← fit 256 amount, data := ← asBytes data, fees,
    access := ← access.mapM accessEntry, blobs := ← blobs.mapM (fixed 32) }

private def order := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

/-- A wrong tuple shape or overflowing integer invalidates the transaction.
A well-formed but unverifiable authorization is paid for and skipped. -/
private def authorization (chain : Nat) (item : Rlp) : Read (Option Authorization) := do
  let bad := "TYPE_4_INVALID_AUTHORIZATION_FORMAT"
  let signature := "TYPE_4_INVALID_AUTHORITY_SIGNATURE"
  let .list [id, target, nonce, v, r, s] := item | throw bad
  let chainId ← (integer id).mapError (fun _ => bad)
  let addr := Address.ofWord (← (fixed 20 target).mapError (fun _ => bad))
  let n ← (integer nonce 64).mapError (fun _ => bad)
  let parity ← (integer v 8).mapError (fun _ => signature)
  let x ← (integer r).mapError (fun _ => signature)
  let y ← (integer s).mapError (fun _ => signature)
  unless (chainId == 0 || chainId == chain) && n < 2^64 - 1 && parity ≤ 1 &&
      x > 0 && x < order && y > 0 && y ≤ order / 2 do return none
  let hash := Keccak.hash (⟨#[5]⟩ ++ (← encode (.list [id, target, nonce])))
  match Prague.Precompile.recoverAddress Crypto.Gnark.curves hash
      parity.toUInt8 (BitVec.ofNat 256 x) (BitVec.ofNat 256 y) with
  | .ok authority => return some ⟨authority, addr, BitVec.ofNat 64 n⟩
  | .error .invalid => return none
  | .error .unavailable => throw "secp256k1 recovery unavailable"

private def payload (chain : Nat) (kind : Nat) (xs : List Rlp) : Read Fields := do
  let simple (price : Rlp) : Read Fees := do
    let p ← integer price
    return ⟨p, p, none⟩
  if kind != 0 then
    let id :: _ := xs | throw "RLP_TOO_FEW_ELEMENTS"
    unless (← integer id) = chain do throw "INVALID_CHAINID"
  match kind, xs with
  | 0, [n, p, g, to, v, d] => fields n g to v d (← simple p)
  | 1, [_, n, p, g, to, v, d, .list a] => fields n g to v d (← simple p) a
  | 2, [_, n, tip, cap, g, to, v, d, .list a] =>
    fields n g to v d ⟨← integer cap, ← integer tip, none⟩ a
  | 3, [_, n, tip, cap, g, to, v, d, .list a, price, .list hashes] =>
    fields n g to v d ⟨← integer cap, ← integer tip, some (← integer price)⟩ a hashes
  | 4, [_, n, tip, cap, g, to, v, d, .list a, .list auth] =>
    let tx ← fields n g to v d ⟨← integer cap, ← integer tip, none⟩ a
    if tx.to.isNone then throw "TYPE_4_TX_CONTRACT_CREATION"
    return { tx with authorizations := ← auth.mapM (authorization chain) }
  | 4, _ => throw "TYPE_4_INVALID_AUTHORIZATION_FORMAT"
  | _, _ => throw "RLP_INVALID_DATA"

structure Transaction extends Fields where
  kind : Nat
  signing : ByteArray
  parity : Nat
  r : Nat
  s : Nat

def tagged (kind : Nat) (body : ByteArray) : ByteArray :=
  if kind = 0 then body else ⟨#[kind.toUInt8]⟩ ++ body

def decode (chain : Nat) (wire : ByteArray) : Read Transaction := do
  let first :: tail := wire.data.toList | throw "RLP_ERROR_EOF"
  let kind := if first.toNat < 128 then first.toNat else 0
  if first.toNat = 0 || kind > 4 then throw "TYPE_NOT_SUPPORTED"
  let some (.list all) := Rlp.decode (if kind == 0 then first :: tail else tail)
    | throw (if kind == 4 then "TYPE_4_INVALID_AUTHORIZATION_FORMAT" else "RLP_INVALID_DATA")
  if kind = 3 && all.length == 4 then throw "TYPE_3_TX_WITH_FULL_BLOBS"
  let s :: r :: v :: rest := all.reverse | throw "RLP_TOO_FEW_ELEMENTS"
  let args := rest.reverse
  let body ← payload chain kind args
  let r ← integer r
  let s ← integer s
  let v ← integer v
  let protectedSig := kind == 0 && v ≥ 35
  let parity := if kind != 0 then v else if protectedSig then (v - 35) % 2 else v - 27
  if protectedSig && (v - 35) / 2 != chain then throw "INVALID_CHAINID"
  unless (kind != 0 || v ≥ 27) && parity ≤ 1 && r > 0 && r < order && s > 0 && s ≤ order / 2 do
    throw "INVALID_SIGNATURE_VRS"
  let suffix := if protectedSig then [Rlp.uint chain, .uint 0, .uint 0] else []
  let signing := tagged kind (← encode (.list (args ++ suffix)))
  return ⟨body, kind, signing, parity, r, s⟩

def Transaction.recover (t : Transaction) : Read (Read Address) := do
  match Prague.Precompile.recoverAddress Crypto.Gnark.curves (Keccak.hash t.signing)
      t.parity.toUInt8 (BitVec.ofNat 256 t.r) (BitVec.ofNat 256 t.s) with
  | .ok a => return .ok a
  | .error .invalid => return .error "INVALID_SIGNATURE_VRS"
  | .error .unavailable => throw "secp256k1 recovery unavailable"

def Transaction.envelope (t : Transaction) (sender : Address) (base : Nat) : Envelope :=
  let price := min t.fees.cap (base + t.fees.priority)
  ⟨sender, t.to, t.gas, t.data, t.value, t.access,
    { gasPrice := BitVec.ofNat 256 price, blobHashes := t.blobs }, t.authorizations⟩

def Transaction.validate (t : Transaction) (e : Envelope) : Read Unit := do
  if t.nonce ≥ 2 ^ 64 then throw "NONCE_OVERFLOW"
  if t.nonce == 2 ^ 64 - 1 then throw "NONCE_IS_MAX"
  if e.gas < e.intrinsic then throw "INTRINSIC_GAS_TOO_LOW"
  if e.gas < e.calldataFloor then throw "INTRINSIC_GAS_BELOW_FLOOR_GAS_COST"
  if e.to.isNone && e.data.size > 49152 then throw "INITCODE_SIZE_EXCEEDED"
  if t.kind == 4 && t.authorizations.isEmpty then throw "TYPE_4_EMPTY_AUTHORIZATION_LIST"

def Transaction.admit (t : Transaction) (sender : Address) (b : Block) (w : World)
    (gasUsed blobUsed : Nat) : Read Envelope := do
  let e := t.envelope sender b.basefee.toNat
  t.validate e
  if e.gas + gasUsed > b.gasLimit.toNat then throw "GAS_ALLOWANCE_EXCEEDED"
  if t.fees.priority > t.fees.cap then throw "PRIORITY_GREATER_THAN_MAX_FEE_PER_GAS"
  if t.fees.cap < b.basefee.toNat then throw "INSUFFICIENT_MAX_FEE_PER_GAS"
  if let some price := t.fees.blobCap then
    if e.to.isNone then throw "TYPE_3_TX_CONTRACT_CREATION"
    if t.blobs.isEmpty then throw "TYPE_3_TX_ZERO_BLOBS"
    if t.blobs.any (fun h => h.toNat >>> 248 != 1) then throw "TYPE_3_TX_INVALID_BLOB_VERSIONED_HASH"
    if price < b.blobbasefee.toNat then throw "INSUFFICIENT_MAX_FEE_PER_BLOB_GAS"
    if e.blobGas + blobUsed > maxBlobGas then throw "TYPE_3_TX_MAX_BLOB_GAS_ALLOWANCE_EXCEEDED"
  let payer := w.account sender
  if !payer.code.isEmpty && (delegationTarget payer.code).isNone then throw "SENDER_NOT_EOA"
  if payer.nonce.toNat < t.nonce then throw "NONCE_MISMATCH_TOO_HIGH"
  if t.nonce < payer.nonce.toNat then throw "NONCE_MISMATCH_TOO_LOW"
  let reserve := e.gas * t.fees.cap + e.blobGas * t.fees.blobCap.getD 0
  if payer.balance.toNat < reserve + t.value.toNat then throw "INSUFFICIENT_ACCOUNT_FUNDS"
  return e

/-- Some fixtures allow several exception labels. The RLP decoder reports
malformed input as a class, without guessing the originating client diagnostic. -/
def rejection (expected reason : String) : Read Unit := do
  let codes := expected.splitOn "|"
  let matchesRlp := reason.startsWith "RLP_" && codes.any fun s =>
    s.startsWith "TransactionException.RLP_"
  unless matchesRlp || codes.contains ("TransactionException." ++ reason) ||
      codes.contains ("BlockException." ++ reason) do
    throw s!"expected {expected}, got {reason}"

def check (j : Json) : Read Bool := do
  let result ← field j "result" >>= (field · "Prague")
  let raw ← bytes j "txbytes"
  let answer : Read (Read (Address × Nat)) := do
    match decode 1 raw with
    | .error why => return .error why
    | .ok t =>
      let e := t.envelope 0 0
      if let .error why := t.validate e then return .error why
      return (← t.recover).map fun a => (a, e.intrinsic)
  match ← answer, text result "exception" with
  | .error why, .ok expected =>
    rejection expected why
    return false
  | .error why, _ => throw s!"unexpected rejection {why}"
  | .ok _, .ok expected => throw s!"expected rejection {expected}"
  | .ok (sender, gas), _ => do
    expectBytes "transaction hash" (Keccak.hash raw) (← bytes result "hash")
    unless sender == (← addr result "sender") && gas == (← nat result "intrinsicGas") do
      throw "transaction sender or intrinsic gas mismatch"
    return true

end Signed
end Tests.Execution
