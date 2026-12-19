import Omegyu.Dsl.Budgets
import Omegyu.Std.ERC.Interfaces.Introspection
import Omegyu.Dsl.Packing

/-!
# An ERC-1271 signer with nested approval thresholds

A signer publishes one active digest at a time. Publishing zero revokes
it. A committee contributes its assigned weight only after its own
threshold passes. Clients supply an empty signature to check approvals.

Use a domain-separated digest with the intended application, chain,
validator, action and nonce. The application consumes the nonce.
-/

namespace Examples.Quorum

open Omegyu Omegyu.Dsl Omegyu.Std

structure IApprovals where
  approveHash (digest : Bytes32) : Call Unit
  deriving Interface

mutual
  inductive Council where
    | quorum (threshold : U16) (members : List Member)

  inductive Member where
    | signer (account : Address) (weight : U8)
    | committee (council : Council) (weight : U8)
end
deriving instance Storable for Council, Member

structure Ballot where
  policy : Council
  approval : Address → Bytes32
  deriving Storage

inductive Error where
  | InvalidPolicy
  | NotMember
  deriving Errors

inductive Event where
  | Approval (signer : Indexed Address) (digest : Indexed Bytes32)
  deriving Events

/-- Reject empty, unreachable and zero-weight groups at deployment. -/
def validate : Council.Fold U256 where
  signer account weight := do
    require account != 0 && weight != 0 else Error.revert .InvalidPolicy
    return weight.resize
  committee _ weight := do
    require weight != 0 else Error.revert .InvalidPolicy
    return weight.resize
  quorum threshold members := do
    let total ← members.fold 0 fun part acc => pure (part + acc)
    require threshold != 0 && threshold.resize ≤ total else Error.revert .InvalidPolicy
    return 1

/-- Count a signer's seats across the policy, irrespective of weight. -/
def seats : Council.Fold U256 [Address] := fun who => {
  signer account _ := pure (if who == account then 1 else 0)
  committee count _ := pure count
  quorum _ members := members.fold 0 fun part acc => pure (part + acc) }

/-- A committee counts once when it meets its own threshold. Repeated
seats intentionally give their holder more votes. -/
def tally : Council.Fold U256 [Bytes32] := fun digest => {
  signer account weight := do
    let active ← Ballot.store.approval[account].load
    return if active == digest then weight.resize else 0
  committee approved weight :=
    pure (if approved == 1 then weight.resize else 0)
  quorum threshold members := do
    let total ← members.fold 0 fun part acc => pure (part + acc)
    return if threshold.resize ≤ total then 1 else 0 }

def setup : Constructor [Council] Unit := fun policy => do
  let _ ← policy.fold validate
  Ballot.store.policy.set policy

def approvals : IApprovals.Impl where
  approveHash digest := do
    let count ← Ballot.store.policy.fold (seats caller)
    require count != 0 else Error.revert .NotMember
    Ballot.store.approval[caller] ≔ digest
    Event.emit (.Approval caller digest)

def validation : IERC1271.Impl where
  isValidSignature digest signature := do
    if digest.asWord != 0 && signature.length == 0 then
      let ok ← Ballot.store.policy.fold (tally digest)
      return if ok == 1 then 0x1626ba7e else 0xffffffff
    else
      return 0xffffffff

set_option maxHeartbeats 1600000 in
def contract : Contract :=
  (approvals.module ++ validation.module).deployed "Quorum" setup

-- Price the first approval by a member of a newly deployed, flat council.
def approvalCase (n : Nat) : Except String (Resources.Scenario contract IApprovals.approveHash.sig) :=
  let members := (List.range n).map fun i => Member.signer (BitVec.ofNat 160 (4096 + i)) 1
  .ok { sender := 4096, constructor := (toVal (Council.quorum 1 members), ()), args := (1, ()) }

def certified := certify_equations contract [
  .method IApprovals.approveHash.sig (.cases (.between 1 12) approvalCase) (fun n =>
    let pairs := n * (n - 1) / 2
    let memory := 6 + n * (n + 5) / 2
    { gas := .total (29_074 + 3_298 * n + 3 * pairs + Evm.Gas.Memory.price memory),
      memory, stack := 35 }) ]

end Examples.Quorum
