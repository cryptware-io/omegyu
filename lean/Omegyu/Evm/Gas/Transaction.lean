import Omegyu.Evm.Gas.Frame.Law

/-!
# Fork-specific transaction accounting

The input is a decoded, admitted Ethereum transaction with the
effective gas price and versioned hashes supplied by the block.
Signature recovery, fee selection and block validity are outside
the execution model. Blob gas is a separate resource.
-/

namespace Omegyu.Evm.Gas

namespace Envelope

def intrinsic (t : Envelope) (fork : Fork := .prague) : Nat := fork.rules.intrinsic t

def required (t : Envelope) (fork : Fork := .prague) : Nat :=
  max (t.intrinsic fork) (fork.fees.floor t)

def budget (t : Envelope) (fork : Fork := .prague) : Nat := t.gas - t.intrinsic fork

def blobGas (t : Envelope) (fork : Fork := .prague) : Nat := fork.fees.blobGas * t.tx.blobHashes.length

def prepayment (t : Envelope) (b : Block) (fork : Fork := .prague) : Nat :=
  t.gas * t.tx.gasPrice.toNat + t.blobGas fork * b.blobbasefee.toNat

/-- Reserve the fee and start with empty transaction-local storage and logs. -/
def prepaid (t : Envelope) (b : Block) (w : World) (fork : Fork := .prague) : World :=
  let payer := w.account t.sender
  let paid := { payer with balance := BitVec.ofNat 256 (payer.balance.toNat - t.prepayment b fork) }
  { accounts := w.accounts.insert t.sender paid }

/-- Charge the sender before considering any authorizations. -/
def debited (t : Envelope) (b : Block) (w : World) (fork : Fork := .prague) : World :=
  let before := t.prepaid b w fork
  let paid := before.account t.sender
  { before with accounts := before.accounts.insert t.sender { paid with nonce := paid.nonce + 1 } }

def authorized (t : Envelope) (b : Block) (w : World) (fork : Fork := .prague) :
    Authorization.Result :=
  t.authorizations.foldl Authorization.apply { accounts := (t.debited b w fork).accounts }

/-- Value transfer and all frame effects can roll back to this point.
Authorizations survive even an exceptional halt of the first frame. -/
def reserved (t : Envelope) (b : Block) (w : World) (fork : Fork := .prague) : World :=
  { accounts := (t.authorized b w fork).accounts }

def delegation (t : Envelope) (b : Block) (w : World) (fork : Fork := .prague) : Option Address :=
  t.to.bind fun a => delegationTarget ((t.reserved b w fork).account a).code

def authorities (t : Envelope) : List Address :=
  t.authorizations.filterMap fun item => item.map (·.authority)

def target (t : Envelope) (w : World) : Address :=
  match t.to with
  | some addr => addr
  | none => Creation.address t.sender (w.account t.sender).nonce t.data none

/-- Access list duplicates pay repeatedly. Membership alone determines
warmth. A list entry warms a key only at its specified storage address. -/
def warm (t : Envelope) (b : Block) (w : World) (addr : Address) (fork : Fork := .prague) : Journal :=
  let beneficiary := if fork.fees.warmCoinbase then [b.coinbase] else []
  { accounts := t.sender :: addr :: beneficiary ++ fork.system.precompiles ++ t.access.map Prod.fst ++
      t.authorities ++ (t.delegation b w fork).toList
    slots := t.access.flatMap fun p => p.2.map (p.1, ·)
    created := if t.to.isNone then [addr] else [] }

def message (t : Envelope) (addr : Address) (code : ByteArray) : Message :=
  { self := addr, caller := t.sender, origin := t.sender, tx := t.tx, value := t.value
    codeAddress := t.to, code := if t.to.isNone then t.data else code
    data := if t.to.isNone then .empty else t.data }

end Envelope

/-- Rejection precedes execution. A missing external premise and a
contract failure have distinct types. -/
inductive Rejection where
  | intrinsic
  | initCode
  | nonce
  | funds
  | fee
  | blockLimit
  | blobCreation
  | authorizationCreation
  | missing (request : Missing)

structure Receipt (t : Envelope) (fork : Fork := .prague) where
  funded : t.required fork ≤ t.gas
  answer : Answer (t.budget fork) 0
  block : Block
  target : Address
  rollback : World
  authorizationRefund : Nat

namespace Receipt

variable {t : Envelope} {fork : Fork}

def events (r : Receipt t fork) : History := r.answer.ledger.events

def stack (r : Receipt t fork) : Nat := r.events.peak Event.height
def memory (r : Receipt t fork) : Nat := r.events.peak Event.size

def gross (r : Receipt t fork) : Nat := t.intrinsic fork + r.events.gross

def refund (r : Receipt t fork) : Nat :=
  min (r.gross / fork.fees.refundQuotient) ((r.authorizationRefund : Int) + (r.answer.result.journal {}).refund).toNat

/-- A data floor can raise the settled price after the refund.
It never consumes the budget the frame sees at entry. -/
def gasUsed (r : Receipt t fork) : Nat := max (fork.fees.floor t) (r.gross - r.refund)

def floorAdjustment (r : Receipt t fork) : Nat := fork.fees.floor t - (r.gross - r.refund)

def success (r : Receipt t fork) : Bool :=
  match r.answer.result with
  | .returned .. => true
  | _ => false

/-- The blob fee is burnt separately and never enters the refund cap. -/
def fee (r : Receipt t fork) : Nat :=
  r.gasUsed * t.tx.gasPrice.toNat + t.blobGas fork * r.block.blobbasefee.toNat

/-- Charge the net fee, apply deletions and clear transient storage
after choosing which frame effects commit. -/
def finalize (r : Receipt t fork) (committed : World) : World :=
  let unused := (t.gas - r.gasUsed) * t.tx.gasPrice.toNat
  let tip := r.gasUsed * (t.tx.gasPrice.toNat - r.block.basefee.toNat)
  let paid := (committed.credit t.sender (BitVec.ofNat 256 unused)).credit
    r.block.coinbase (BitVec.ofNat 256 tip)
  let deleted := (r.answer.result.journal {}).deletions
  { paid with transient := {}, accounts := deleted.foldl (fun m a => m.erase a) paid.accounts }

/-- The world for a following transaction. The sender already paid
the full limit and consumed its nonce before execution. -/
def settled (r : Receipt t fork) : World :=
  r.finalize (match r.answer.result with
    | .returned data after _ => if t.to.isNone then after.installCode r.target data else after
    | _ => r.rollback)

end Receipt

structure Prepared (t : Envelope) (fork : Fork := .prague) where
  target : Address
  rollback : World
  request : Option (Request (t.budget fork) fork)

/-- Resolve the executable bytes from the actual destination account.
Creation takes the entire transaction payload as init code, including
constructor arguments. -/
def prepare (t : Envelope) (b : Block) (w : World) (fork : Fork := .prague) :
    Except Rejection (Prepared t fork) := do
  if t.gas > b.gasLimit.toNat ∨ b.gasLimit.toNat > fork.fees.maxBlockGas then throw .blockLimit
  if t.to.isNone && t.data.size > 49152 then throw .initCode
  if t.to.isNone && !t.tx.blobHashes.isEmpty then throw .blobCreation
  if t.to.isNone && !t.authorizations.isEmpty then throw .authorizationCreation
  if t.tx.gasPrice < b.basefee then throw .fee
  let payer := w.account t.sender
  if payer.nonce = -1 then throw .nonce
  if payer.balance.toNat < t.prepayment b fork + t.value.toNat then throw .funds
  let addr := t.target w
  let msg := t.message addr ((t.reserved b w fork).executable addr)
  let journal := t.warm b w addr fork
  if t.to.isNone then
    match (t.prepaid b w fork).beginCreation t.sender addr t.value with
    | .refused rollback => return ⟨addr, rollback, none⟩
    | .enter rollback initial => return ⟨addr, rollback, some ⟨b, w, 0, msg, initial, journal⟩⟩
  else
    let reserved := t.reserved b w fork
    let some initial := reserved.transfer t.sender addr t.value | throw .funds
    return ⟨addr, reserved, some ⟨b, w, 0, msg, initial, journal⟩⟩

/-- A valid transaction gets a bill even on failure. A collision
consumes the execution budget without entering any constructor. -/
def transact {fork : Fork} (oracle : Oracle fork) (t : Envelope) (b : Block) (w : World) :
    Except Rejection (Receipt t fork) := do
  if funded : t.required fork ≤ t.gas then
    let p ← prepare t b w fork
    match p.request with
    | none => return ⟨funded, .failed _ .collision, b, p.target, p.rollback, (t.authorized b w fork).refund⟩
    | some r =>
      match execute oracle r with
      | .error missing => throw (.missing missing)
      | .ok out => return ⟨funded, out, b, p.target, p.rollback, (t.authorized b w fork).refund⟩
  else throw .intrinsic

end Omegyu.Evm.Gas
