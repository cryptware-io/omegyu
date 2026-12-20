import Tests.Combinations.Harness

/-! # Changes of call context around a read-only frame -/

namespace Tests.Combinations.Frames

open Omegyu Omegyu.Dsl Omegyu.Check

structure Fields where
  saved : AtSlot 9 U256
  staged : AtSlot 9 U256 .transient
  deriving Storage

inductive Event where
  | Seen (sender : Indexed Address) (value : U256)
  deriving Events

structure IEffects where
  choose (mode : U256) : Call U256
  deriving Interface

/-- Each effect is conditional. Entering the method alone is legal in a static frame. -/
def effects : IEffects.Impl where
  choose mode := do
    if mode == 1 then Fields.store.saved ≔ 19
    if mode == 2 then Fields.store.staged ≔ 23
    if mode == 3 then Event.emit (.Seen caller mode)
    if mode == 4 then
      let a ← create (raw [])
      requireElse (a != 0) (panicWith 0x01)
    if mode == 5 then
      let a ← create2 (raw []) 7
      requireElse (a != 0) (panicWith 0x01)
    if mode == 6 then
      let ok ← rawCall caller (raw []) 1
      requireElse ok (panicWith 0x01)
    if mode == 7 then panicWith 0x12
    -- Even a write of the existing value is forbidden in a static frame.
    if mode == 8 then Fields.store.saved ≔ 0
    return 41 + (← Fields.store.saved.load) + (← Fields.store.staged.load)

def writer : Contract := effects.module.deployed "Effects" (layout := .use Fields.layout)

structure IBridge where
  forward (target : Address) (input : Bytes) (delegate : Bool) : Call Bool
  deriving Interface

/-- The caller supplies no payment. Both child frames inherit the static flag. -/
def bridge : IBridge.Impl where
  forward target input delegate := do
    if delegate then return ← delegateCall target input
    rawCall target input

def relay : Contract :=
  bridge.module.deployed "Bridge" (layout := .use Fields.layout)
    (receive := Receiver.ofCode (pure ()))

structure ILens where
  peek (target : Address) (input : Bytes) : View Bytes
  deriving Interface

def lens : ILens.Impl where
  peek target input := do
    let (ok, reply) ← staticCall target input
    return ABI.encode ok ++ reply

def inspector : Contract :=
  lens.module.deployed "Lens" (receive := Receiver.ofCode (pure ()))

def wire (sig : Sig) (args : Values sig.params) : Bytes :=
  (Request.method sig (Values.encode sig.params args)).data.data.toList

/-- The source world's installed-call oracle assumes a static-compatible child.
Check the outer IR and bytecode directly for a child that violates this assumption. -/
def readOnly (net : Net) (target : Address) (input : Bytes) (expected : ByteArray) :
    Except String Unit := do
  let data : ByteArray := ⟨(wire ILens.peek.sig (target, input, ())).toArray⟩
  let some program := net.programs.find? (·.address == 113) | throw "missing lens program"
  let .ok start := net.chain.funded alice 113 0 | throw "could not enter the lens"
  let .returned output _ := net.intermediate program alice data 0 start net.world
    | throw "the lens IR failed to report its child's status"
  let result := encoded .bytes expected.data.toList
  expect "static result in IR" (Ended.returned output) result
  let msg : Evm.Message :=
    { self := 113, code := net.world.executable 113, caller := alice, origin := alice, data }
  let run := Evm.execute fuel net.chain.toBlock msg net.world
  let .returned answer := run.outcome | throw "the lens failed to report its child's status"
  expect "static result in bytecode" (Ended.returned answer) result
  metered net 113 ILens.peek.sig (target, input, ()) result
  expect "static logs" run.world.logs.size net.world.logs.size
  for account in [111, 112, 113] do
    expect "persistent slot" (run.world.sload account 9) 0
    expect "transient slot" (run.world.tload account 9) 0
    expect "nonce" (run.world.account account).nonce (net.world.account account).nonce
    expect "balance" (run.world.account account).balance (net.world.account account).balance

def staticFrames : Test := both "static refusal through CALL and DELEGATECALL" fun share => do
  let net ← Net.new.deploy writer alice 111 () (share := share)
  let net ← net.deploy relay alice 112 () (share := share)
  let net ← net.deploy inspector alice 113 () (share := share)
  let net := (net.fund 111 2).fund 112 2
  -- The branch without effects succeeds. An explicit revert preserves its data.
  let reverted := wordBytes [0] ++ (Failure.panic 0x12).data
  for (mode, result) in [(0, wordBytes [1, 41]), (7, reverted)] do
    let data := wire IEffects.choose.sig (mode, ())
    let _ ← step net 113 ILens.peek.sig (111, data, ()) (encoded .bytes result.data.toList)
    for delegate in [false, true] do
      let nested := wire IBridge.forward.sig (111, data, delegate, ())
      let _ ← step net 113 ILens.peek.sig (112, nested, ())
        (encoded .bytes (wordBytes [1, if mode = 0 then 1 else 0]).data.toList)
  for (mode, answer) in [(1, 60), (2, 64), (3, 41), (4, 41), (5, 41), (6, 41), (8, 41)] do
    let args := (mode, ())
    -- The same method and payload must work without the static constraint.
    let _ ← step net 111 IEffects.choose.sig args (words [answer])
    let data := wire IEffects.choose.sig args
    readOnly net 111 data (wordBytes [0])
    for delegate in [false, true] do
      let request := (111, data, delegate, ())
      let _ ← step net 112 IBridge.forward.sig request (words [1])
      readOnly net 112 (wire IBridge.forward.sig request) (wordBytes [1, 0])

structure IOrigin where
  checkSender (expected : Address) : View Bool
  deriving Interface

def originCheck : IOrigin.Impl where
  checkSender expected := pure (caller == expected)

def verifier : Contract := originCheck.module.deployed "Origin"

structure IWorker where
  apply (expected : Address) (abort : Bool) : Payable Unit
  deriving Interface

/-- Read the implementation's immutable address in the host's storage context. -/
def worker : IWorker.Impl.Given Address where
  apply expected abort := do
    let peer ← immutable
    let ok ← (IOrigin.Handle.mk peer).checkSender self
    requireElse (ok && caller == expected) (panicWith 0x01)
    Fields.store.saved += callvalue
    Fields.store.staged += 7
    Event.emit (.Seen caller callvalue)
    requireElse (!abort) (panicWith 0x01)

def logic : Contract := worker.module.deployed "Worker" (show Constructor [Address] Address from
  fun peer => pure peer) (layout := .use Fields.layout)

structure IHost where
  run (abort : Bool) : Payable U256
  current : View U256
  deriving Interface

/-- The host stages a value for delegated code and clears it after a static self-read. -/
def host : IHost.Impl.Given Address where
  run abort := do
    let target ← immutable
    Fields.store.staged ≔ 3
    let passed ← delegateCall target (ABI.calldata IWorker.apply.sig (caller, abort))
    requireElse (passed != abort) (panicWith 0x01)
    let n ← (IHost.Handle.mk self).current
    Fields.store.staged ≔ 0
    return n
  current := do return (← Fields.store.saved.load) * 100 + (← Fields.store.staged.load)

def proxy : Contract := host.module.deployed "Host" (show Constructor [Address] Address from
  fun target => pure target) (layout := .use Fields.layout)

def delegation : Test := both "delegated immutables and local rollback" fun share => do
  let net ← (Net.new.fund alice 20).deploy verifier alice 114 () (share := share)
  let net ← net.deploy logic alice 115 (114, ()) (share := share)
  let net ← net.deploy proxy alice 116 (115, ()) (share := share)
  let net ← step net 116 IHost.run.sig (false, ()) (words [510]) 5
  let net ← step net 116 IHost.run.sig (true, ()) (words [503]) 6
  let net ← step net 116 IHost.run.sig (false, ()) (words [710]) 2
  let net ← step net 116 IHost.current.sig () (words [700])
  expect "only successful frames logged" net.world.logs.size 2
  expect "host address" (net.world.logs.toList.map (·.address)) [116, 116]
  expect "worker slot" (net.world.sload 115 9) 0
  expect "payments belong to the host" (net.world.account 116).balance 13

def tests : List Test := [staticFrames, delegation]

end Tests.Combinations.Frames
