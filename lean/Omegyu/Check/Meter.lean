import Omegyu.Compile.Emit.Spec
import Omegyu.Evm.Gas.Transaction
import Omegyu.Evm.Prague.Precompile
import Omegyu.Lang.World

/-!
# Comparing contracts under a Prague execution budget

Execute the root bytecode with the caller's budget. Replay its direct
children from the IR machine's own snapshots with the recorded grants
and entry journals. Source execution computes its own replies and effects.
Only a matched child that exhausted its grant is refused for lack of gas.
-/

namespace Omegyu.Check

open Evm

/-- Gas available to the first instruction, after the intrinsic charge.
The caller supplies the transaction's access list for initial warmth. -/
structure Meter where
  gas : Nat
  access : Gas.AccessList := []

namespace Meter

/-- A GAS operand depends on the caller's remaining budget. A literal
operand must agree with the request even if the 63/64 cap reduced it. -/
def requested (gas : CallGas) (operand : Option Nat) : Bool :=
  match gas with
  | .all => operand.isSome
  | .request n _ => operand == some n

def agrees (a : Gas.Admission) (op : Op) (gas : CallGas) (msg : Message) : Bool :=
  a.op == op && requested gas a.requested && a.msg.codeAddress == msg.codeAddress &&
    a.msg.self == msg.self && a.msg.caller == msg.caller && a.msg.value == msg.value &&
    a.msg.static == msg.static && a.msg.data == msg.data

def matchesRecord (parent : Message) (a : Gas.Admission) (record : CallRecord) : Bool :=
  let call (kind : Ir.CallKind) (target : Address) (value : U256)
      (input : ByteArray) (gas : CallGas) :=
    agrees a (Compile.Emit.callOp kind) gas (Compile.Emit.calleeMessage parent {} kind target value input)
  match record with
  | .call i gas =>
    let kind := match i.request with
      | .method sig _ => Ir.CallKind.ofView sig.view
      | _ => .ordinary
    call kind i.target i.value i.request.data gas
  | .staticCall target input gas => call .static target 0 ⟨input.toArray⟩ gas
  | .delegate target input gas => call .delegate target 0 ⟨input.toArray⟩ gas
  | .create req =>
    a.op == (if req.salt.isSome then .create2 else .create) && a.msg.caller == parent.self &&
      a.msg.value == req.value && (a.msg.code == req.bytes || a.msg.code.isEmpty)
  | .hasCode _ => false

/-- Index siblings separately so that a retry with identical calldata can
see a different grant or a storage key warmed by an earlier success. -/
def schedule : Nat → Message → List Gas.Subtrace → Schedule
  | 0, _, _ => .plain
  | depth + 1, msg, children =>
    let items := children.toArray
    .metered fun i record => do
      let .child gas entry nested ← items[i]?
      guard (matchesRecord msg entry record)
      if h : gas < 2^256 then
        return (⟨gas, h⟩, entry.exhausted, schedule depth entry.msg nested)
      else none

/-- The IR only interprets the top frame. Descendants run as bytecode
from the IR's pre-call state, with the same original storage for SSTORE. -/
structure Replay where
  block : Block
  original : Evm.World
  children : Array Gas.Subtrace

def Replay.run (r : Replay) (index : Nat) (msg : Message) (world : Evm.World) :
    Option (Outcome × Evm.World) := do
  let .child gas entry _ ← r.children[index]?
  let req : Gas.Request gas :=
    { block := r.block, original := r.original, depth := 1, msg, world, journal := entry.journal }
  let out ← (Gas.execute Prague.Precompile.table.registered req).toOption
  return (out.result.visible, out.result.world world)

/-- Insufficient funds resume a CALL without entering a child. CREATE
reports an attempted frame even if it cannot reserve the endowment. -/
def Replay.resume (r : Replay) (parent : Message) (before : Ir.Machine) (attempt : Ir.Attempt)
    (after : Ir.Machine) : Option Ir.Machine := do
  match attempt with
  | .call spec to sent input =>
    if before.balance < sent then return after
    let .child _ entry _ ← r.children[before.childIndex]?
    let msg := Compile.Emit.calleeMessage parent before.world spec.kind to sent input
    guard (agrees entry (Compile.Emit.callOp spec.kind) spec.gas msg)
  | .create value init salt =>
    let .child _ entry _ ← r.children[before.childIndex]?
    let target := Creation.address parent.self (before.world.account parent.self).nonce init salt
    guard (entry.op == (if salt.isSome then .create2 else .create) &&
      entry.msg.self == target && entry.msg.value == value &&
      (entry.msg.code == init || entry.msg.code.isEmpty))
  return { after with childIndex := before.childIndex + 1 }

/-- Compare a message frame. The surrounding checker owns funding and
settlement. Transaction admission and fee collection belong to `Gas.transact`. -/
def execute (meter : Meter) (block : Block) (original funded : Evm.World) (msg : Message) :
    Except String (Evm.Result × Schedule × Replay) := do
  let env : Gas.Envelope :=
    { sender := msg.caller, to := some msg.self, gas := meter.gas, access := meter.access }
  let req : Gas.Request meter.gas :=
    { block, original, depth := 0, msg, world := funded, journal := env.warm block original msg.self }
  let .ok out := Gas.execute Prague.Precompile.table.registered req
    | throw "missing Prague precompile response"
  let scene := out.result.world original
  let plan := schedule Evm.callDepth msg out.ledger.children
  let replay := { block, original, children := out.ledger.children.toArray : Replay }
  match out with
  | ⟨_, .returned data .., _⟩ => return (⟨.returned data, scene⟩, plan, replay)
  | ⟨_, .reverted data, _⟩ => return (⟨.reverted data, original⟩, plan, replay)
  | ⟨_, .failed why, _⟩ => throw s!"root frame halted exceptionally ({repr why})"

end Meter
end Omegyu.Check
