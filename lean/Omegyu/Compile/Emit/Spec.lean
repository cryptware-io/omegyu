import Omegyu.Compile.Emit.Check
import Omegyu.Evm.Asm.Semantics
import Omegyu.Ir.Avoids

/-!
# What emitted code must do

The statement that `Check.check` proves of the code it accepts (`Sound`):
run on the machine from a call that the intermediate code's context and
machine describe (`Start`), the code runs as the intermediate code does
(`Ends`), as long as the intermediate code leaves the emitter's cells alone
(`Ir.Avoids`) and the calls it makes end as the context's `call` says
(`CallsAgree`).

The run is the machine's without limits, for any number of steps: it either
runs out of them or ends as the intermediate code does.  The limits of the
machine come back through `Asm.execute_unbounded`, and a run that reaches
one claims nothing, as for the machine itself.

The intermediate machine describes every account a callee can observe.
Its own storage, balance and events live separately from its snapshot
of other accounts. The two log histories need only agree per group,
since code cannot read past logs.

A call to this code made static runs it until its first change of state,
which the machine refuses: such a run ends as the intermediate code does,
or with that refusal and the world as it was.

For code that calls, `calling_machineCall` supplies `CallsAgree` by running
the machine on a world that the intermediate machine describes.
-/

namespace Omegyu.Ir.Code

/-- Whether code can start a child frame by calling or creating a contract. -/
def calls : Code → Bool
  | .call .. | .create .. => true
  | .let_ _ _ rest | .sload _ _ _ rest | .sstore _ _ _ rest | .mload _ _ rest
  | .mstore _ _ rest | .mstore8 _ _ rest | .mcopy _ _ _ rest | .calldatacopy _ _ _ rest
  | .codecopy _ _ _ rest | .returndatacopy _ _ _ rest | .returndatasize _ rest
  | .alloc _ _ rest | .keccak _ _ _ rest | .log _ _ _ rest | .extcodesize _ _ rest
  | .balance _ _ rest | .invoke _ _ _ rest => rest.calls
  | .branch _ a b | .join _ _ a b | .loop _ _ _ _ a b | .proc _ _ a b => a.calls || b.calls
  | .jump .. | .continue_ _ | .yield _ | .stop | .ret .. | .revert .. | .panic _ | .limit .. | .bubble
  | .deploy => false

end Omegyu.Ir.Code

namespace Omegyu.Compile.Emit

open Omegyu.Evm

/-- The contract is present. Its own storage, ether and events come from
the intermediate machine, its code and other accounts from the snapshot. -/
structure Mirrors (self : Address) (m : Ir.Machine) (w : World) : Prop where
  storage : ∀ key, w.sload self key = m.storage key
  transient : ∀ key, w.tload self key = m.transient key
  balance : ∀ a, (w.account a).balance = m.holds self a
  nonce : ∀ a, (w.account a).nonce = (m.world.account a).nonce
  code : ∀ a, (w.account a).code = (m.world.account a).code
  present : ∀ a, w.accounts.contains a = (a == self || m.world.accounts.contains a)
  storageOf : ∀ a, a ≠ self → ∀ key, w.sload a key = m.world.sload a key
  transientOf : ∀ a, a ≠ self → ∀ key, w.tload a key = m.world.tload a key
  logsOf : w.logs.toList.filter (·.address != self) =
    m.world.logs.toList.filter (·.address != self)
  logs : ((w.logs.toList.filter (·.address == self)).map fun l => (⟨l.topics, l.data⟩ : Ir.Log))
    = m.logs.reverse

/-- How the machine's end of a call matches what the context's `call`
answers: the same data returned, and the world after it as the machine of
intermediate code after it; the same data reverted; or no data when the
call failed. -/
def Answers (self : Address) : Ir.Answer → Outcome → World → Prop
  | .returned data after, .returned data', world => data' = data ∧ Mirrors self after world
  | .reverted data, .reverted data', _ => data' = data
  | .reverted data, .failed _, _ => data = .empty
  | _, _, _ => False

/-- Delegation selects code at `to` while retaining the parent
account, sender, value and static restriction. -/
def calleeMessage (msg : Message) (world : World) (kind : Ir.CallKind) (to : Address)
    (value : U256) (input : ByteArray) : Message :=
  { self := if kind = .delegate then msg.self else to
    codeAddress := some to
    code := world.executable to
    caller := if kind = .delegate then msg.caller else msg.self
    origin := msg.origin, tx := msg.tx
    value := match kind with
      | .ordinary => value
      | .static => 0
      | .delegate => msg.value
    data := input
    static := if kind = .static then true else msg.static }

/-- For every child frame that settles, the context gives the same
answer as the machine without limits. Calls start after any payment.
Creation starts before the nonce and endowment are reserved, and resumes
with the constructor's effects or the appropriate rollback world. -/
structure CallsAgree (c : Ir.Context) (block : Block) (msg : Message) (depth : Nat) : Prop where
  call : ∀ (m paid : Ir.Machine) (world sent : World) (kind : Ir.CallKind) (gas : CallGas) (to : Address) (value : U256)
      (input : ByteArray) (fuel : Nat),
      Mirrors msg.self m world →
      (if kind.noTransfer then some m else m.pay msg.self to value) = some paid →
      (if kind.noTransfer then some world else world.transfer msg.self to value) = some sent →
      let callee := calleeMessage msg world kind to value input
      match answer (Ir.CallSpec.budget ⟨kind, gas⟩ value) depth callee sent fun _ =>
          Frame.run .unbounded fuel (depth + 1) sent (.enter block callee sent) with
      | .ok (outcome, after) =>
        Answers msg.self (c.call ⟨kind, gas⟩ to (if kind.noTransfer then 0 else value) input paid) outcome after
      | .error _ => True
  create : ∀ (m : Ir.Machine) (s : Scene) (value : U256) (init : ByteArray) (salt : Option U256)
      (child : Message) (w : World) (resume : Outcome → World → U256 × Scene)
      (fuel : Nat) (o : Outcome) (after : World),
    Mirrors msg.self m s.world →
    Effect.create msg s value init salt = .invoke child w resume →
    answer none depth child w (fun _ =>
      Frame.run .unbounded fuel (depth + 1) w (.enter block child w)) = .ok (o, after) →
    let actual := resume o after
    let expected := c.create value init salt m
    actual.1 = expected.1 ∧ actual.2.returndata = expected.2.1 ∧
      actual.2.memory = s.memory ∧ Mirrors msg.self expected.2.2 actual.2.world

/-- How the call that runs emitted code starts, as the intermediate code's
context and machine describe it: its facts, the code it runs, which ends
at `codeEnd` before the runtime code of a constructor, empty memory, the
heap from `heapBase`, nothing returned yet, and the world. -/
structure Start (cert : Check.Certificate) (codeEnd : Nat) (block : Block) (msg : Message)
    (world : World) (c : Ir.Context) (m : Ir.Machine) : Prop where
  address : c.address = msg.self
  caller : c.caller = msg.caller
  origin : c.origin = msg.origin
  callvalue : c.callvalue = msg.value
  calldata : c.calldata = msg.data
  code : c.code = msg.code
  codeEnd : c.codeEnd = codeEnd + cert.runtimeSize
  sameBlock : c.block = block
  sameTx : c.tx = msg.tx
  cells : c.cells = none
  memory : m.memory = fun _ => 0
  heap : m.heap = cert.heapBase
  returned : m.returned = .empty
  mirrors : Mirrors msg.self m world

/-- The runtime code a constructor deploys: the bytes after its own code. -/
def deployedBytes (cert : Check.Certificate) (codeEnd : Nat) (msg : Message) : ByteArray :=
  ByteArray.slicePadded msg.code (BitVec.ofNat 256 codeEnd).toNat cert.runtimeSize

/-- The same end on the machine as in intermediate code: data returned and
the world after as the machine after, the runtime code deployed, data
reverted, return data read past its end or oversized init code, with the
world as at `start`. -/
def Agrees (self : Address) (start : World) (deployed : ByteArray) : Ir.Outcome → Result → Prop
  | .returned data m, ⟨.returned data', w⟩ => data' = data ∧ Mirrors self m w
  | .deployed m, ⟨.returned data', w⟩ => data' = deployed ∧ Mirrors self m w
  | .reverted data, ⟨.reverted data', w⟩ => data' = data ∧ w = start
  | .limited _, ⟨.reverted data, w⟩ => data = Ir.panicData 0x41 ∧ w = start
  | .failed, ⟨.failed .returnDataBounds, w⟩ => w = start
  | .initCodeSize, ⟨.failed .initCodeSize, w⟩ => w = start
  | _, _ => False

/-- How a run of emitted code may end, against the end of its intermediate
code: out of steps, the same end, or, when the call is static, a change of
state refused with the world as at `start`. -/
def Ends (self : Address) (static : Bool) (start : World) (deployed : ByteArray) (o : Ir.Outcome)
    (r : Result) : Prop :=
  r.outcome.exhausted = true ∨ Agrees self start deployed o r ∨
    static = true ∧ (r.outcome = .failed .staticWrite ∨ r.outcome = .failed .staticValue) ∧
      r.world = start

/-- Emitted code runs as its intermediate code: from every start that the
context and machine describe, `depth` calls deep, with calls, if the code
makes any, that end as the context says, and when the intermediate code
leaves the cells alone, the run of the assembly never gets stuck and ends
as `Ends` says, for any number of steps. -/
def Sound (program : Ir.Code) (code : Array Instr) (cert : Check.Certificate) : Prop :=
  ∀ (codeEnd fuel depth : Nat) (block : Block) (msg : Message) (world : World) (c : Ir.Context)
    (m : Ir.Machine),
    Start cert codeEnd block msg world c m → (program.calls = true → CallsAgree c block msg depth) →
    Ir.Avoids ⟨cert.frame, cert.heapBase⟩ c program m →
    ∃ r, Asm.run .unbounded (.ofCode code codeEnd) fuel depth world { msg, block, world } = some r ∧
      Ends msg.self msg.static world (deployedBytes cert codeEnd msg) (program.run c {} m) r

/-- `Sound` for a message, as `Asm.execute` runs it. -/
def SoundExecute (program : Ir.Code) (code : Array Instr) (cert : Check.Certificate) : Prop :=
  ∀ (codeEnd fuel : Nat) (block : Block) (msg : Message) (world : World) (c : Ir.Context)
    (m : Ir.Machine),
    msg.code.size ≠ 0 → Start cert codeEnd block msg world c m →
    (program.calls = true → CallsAgree c block msg 0) →
    Ir.Avoids ⟨cert.frame, cert.heapBase⟩ c program m →
    ∃ r, Asm.execute code codeEnd fuel block msg world .unbounded = some r ∧
      Ends msg.self msg.static world (deployedBytes cert codeEnd msg) (program.run c {} m) r

theorem Sound.execute {program : Ir.Code} {code : Array Instr} {cert : Check.Certificate}
    (sound : Sound program code cert) : SoundExecute program code cert :=
  fun codeEnd fuel block msg world c m nonempty start calls avoids => by
    unfold Asm.execute
    simp only [nonempty, ite_false]
    exact sound codeEnd fuel 0 block msg world c m start calls avoids

end Omegyu.Compile.Emit
