import Tests.Combinations.Harness

/-! # Static calls with live return buffers, loops, callbacks and explicit gas -/

namespace Tests.Combinations.Calls

open Omegyu Omegyu.Dsl Omegyu.Check

inductive Error where
  | Rejected (bad : Bytes)
  deriving Errors

structure IQuery where
  copy (data : Bytes) : View Bytes
  reject (data : Bytes) : View Bytes
  size (data : Bytes) : View U256
  who : View Address
  deriving Interface

def query : IQuery.Impl where
  copy data := pure data
  reject data := Error.revert (.Rejected data)
  size data := pure data.length
  who := pure caller

def service : Contract := query.module.deployed "Query"

structure IArchive where
  capture (target : Address) (data : Bytes) : View Bytes
  bubble (target : Address) (data : Bytes) : View Bytes
  deriving Interface

/-- Keep the revert buffer across a successful call and a call without a result. -/
def archive : IArchive.Impl where
  capture target data := do
    let (ok, failure) ← staticCall target (ABI.calldata IQuery.reject.sig data)
    let (copied, success) ← staticCall target (ABI.calldata IQuery.copy.sig data)
    let (empty, missing) ← staticCall target (raw [])
    requireElse (!ok && copied && !empty) (panicWith 0x01)
    return success ++ missing ++ failure
  bubble target data := (IQuery.reject.sig.withGas (.request 80000)).invoke target data

def recorder : Contract := archive.module.deployed "Archive"

structure IBatch where
  gather (target : Address) (xs : Array Bytes) : View Bytes
  sum (target : Address) (xs : Array Bytes) : View U256
  deriving Interface

def batch : IBatch.Impl where
  gather target xs := forRange xs.count (raw []) fun i acc => do
    let chunk ← (IQuery.Handle.mk target).copy xs[xs.count - 1 - i]
    return acc ++ chunk
  sum target xs := forRange xs.count 0 fun i acc => do
    if xs[i].length == 0 then return acc
    let n ← (IQuery.size.sig.withGas (.request 20000)).invoke target xs[i]
    return acc + n

def collector : Contract := batch.module.deployed "Batch"

structure IObserver where
  sample (target : Address) (n : U256) : Call U256
  pending : View U256
  deriving Interface

structure ICallback where
  readBack : View U256
  deriving Interface

structure Stage where
  pending : AtSlot 5 U256 .transient
  deriving Storage

/-- The outer method owns the transient value until the read-only callback returns. -/
def observe : IObserver.Impl where
  sample target n := do
    Stage.store.pending ≔ n
    let direct ← (IObserver.Handle.mk self).pending
    let indirect ← (ICallback.Handle.mk target).readBack
    Stage.store.pending ≔ 0
    return direct + indirect
  pending := Stage.store.pending.load

def callback : ICallback.Impl where
  readBack := (IObserver.Handle.mk caller).pending

def observer : Contract := observe.module.deployed "Observer" (layout := .use Stage.layout)
def reader : Contract := callback.module.deployed "Callback"

structure IGrants where
  probe (data : Bytes) : View Bytes
  deriving Interface

/-- A 32-byte identity input needs 18 gas. One more byte needs 21. -/
def grants : IGrants.Impl where
  probe data := do
    let (first, before) ← staticCall 4 data (.request 18)
    let (second, after) ← staticCall 4 data (.request 21)
    requireElse (first == (data.length ≤ 32)) (panicWith 0x01)
    requireElse (second == (data.length ≤ 64)) (panicWith 0x01)
    return before ++ after

def meter : Contract := grants.module.deployed "Grants"

structure IRetry where
  retry (target : Address) (data : Bytes) : View Bytes
  deriving Interface

/-- Exhaust the first grant and make the same call again with enough gas. -/
def retryImpl : IRetry.Impl where
  retry target data := do
    let input := ABI.calldata IQuery.copy.sig data
    let (ok, first) ← staticCall target input (.request 0)
    requireElse (!ok && first.length == 0) (panicWith 0x01)
    (IQuery.copy.sig.withGas (.request 40000)).invoke target data

def retry : Contract := retryImpl.module.deployed "Retry"

def buffers : Test := both "static replies survive later calls and reverts" fun share => do
  let net ← Net.new.deploy service alice 101 () (share := share)
  let net ← net.deploy recorder alice 102 () (share := share)
  for n in sizes do
    let data := payload n
    let ok := wordBytes (Values.encode [.bytes] (data, ()))
    let bad := (Failure.error Error.Rejected.decl (Values.encode [.bytes] (data, ()))).data
    let _ ← step net 102 IArchive.capture.sig (101, data, ())
      (encoded .bytes (ok ++ bad).data.toList)
    let _ ← step net 102 IArchive.bubble.sig (101, data, ()) (.reverted bad)

def loops : Test := both "loop-carried bytes and branch-dependent static calls" fun share => do
  let net ← Net.new.deploy service alice 101 () (share := share)
  let net ← net.deploy collector alice 103 () (share := share)
  for lengths in [[], [0], [1, 0, 33], [65, 31, 0, 32, 4]] do
    let xs := lengths.map payload
    let _ ← step net 103 IBatch.gather.sig (101, xs, ()) (encoded .bytes xs.reverse.flatten)
    let _ ← step net 103 IBatch.sum.sig (101, xs, ()) (words [BitVec.ofNat 256 lengths.sum])

def callbacks : Test := both "static self-call and nested transient read" fun share => do
  let net ← Net.new.deploy observer alice 104 () (share := share)
  let net ← net.deploy reader alice 105 () (share := share)
  let net ← step net 104 IObserver.sample.sig (105, 37, ()) (words [74])
  let net ← step net 104 IObserver.pending.sig () (words [0])
  let net ← step net 104 IObserver.sample.sig (105, -1, ()) (panic 0x11)
  let _ ← step net 104 IObserver.pending.sig () (words [0])

def native : Test := both "identity calls at Prague gas thresholds" fun share => do
  let net ← Net.new.deploy meter alice 106 () (share := share)
  let tx : Evm.Transaction :=
    { precompiles := Evm.Prague.Precompile.table.reference fun _ _ => none }
  for n in sizes do
    let data := payload n
    let expected := (if n ≤ 32 then data else []) ++ (if n ≤ 64 then data else [])
    let _ ← step net 106 IGrants.probe.sig (data, ()) (encoded .bytes expected) (tx := tx)

/-- A failed child returns an empty buffer. Its successful retry must use
its own grant, even though the selector and arguments have not changed. -/
def exhausted : Test := both "a zero-gas static call leaves enough gas to retry" fun share => do
  let net ← Net.new.deploy service alice 101 () (share := share)
  let net ← net.deploy retry alice 107 () (share := share)
  for n in sizes do
    let data := payload n
    let _ ← step net 107 IRetry.retry.sig (101, data, ()) (encoded .bytes data) (gasSensitive := true)

/-- A grant from another request must never turn a successful child into
a failed call. Corrupt the operand, keeping the original target and bytes. -/
def wrongGrant : Test := both "reject a grant for a different request" fun share => do
  let net ← Net.new.deploy service alice 101 () (share := share)
  let net ← net.deploy retry alice 107 () (share := share)
  let sig := IRetry.retry.sig
  let req := Request.method sig (Values.encode sig.params (101, [], ()))
  let msg : Evm.Message :=
    { self := 107, caller := alice, origin := alice, data := req.data, code := net.world.executable 107 }
  let meter : Meter := { gas := 500000 }
  let (_, _, replay) ← meter.execute net.chain.toBlock net.world net.world msg
  let #[.child 0 low [], .child 40000 high []] := replay.children
    | throw "the retry must receive two separate grants"
  unless low.exhausted && !high.exhausted do throw "only the first call should exhaust its grant"
  let children := #[Evm.Gas.Subtrace.child 0 {low with requested := some 1} [], .child 40000 high []]
  let schedule := Meter.schedule net.chain.depth msg children.toList
  let .error (.panic 1) := net.chain.transact alice 107 req (schedule := schedule)
    | throw "the source accepted exhaustion for an unrelated gas operand"
  let some p := net.programs.find? (·.address == 107) | throw "missing retry program"
  let .ok start := net.chain.funded alice 107 0 | throw "missing retry state"
  let .failed := net.intermediate p alice req.data 0 start net.world
      (replay := some { replay with children })
    | throw "the IR accepted a grant for another request"

structure PriceState where
  current : AtSlot 6 U256
  deriving Storage

structure IPrice where
  read : View U256
  write (n : U256) : Call Unit
  deriving Interface

def price : IPrice.Impl where
  read := PriceState.store.current.load
  write n := do PriceState.store.current ≔ n

def priced : Contract := price.module.deployed "Price" (layout := .use PriceState.layout)
  (receive := Receiver.ofCode (pure ()))

structure IClient where
  warmed (target : Address) : View Bool
  probe (target : Address) : Call U256
  limited (target : Address) : View U256
  nested (target : Address) : View Bool
  deriving Interface

def client : IClient.Impl where
  warmed target := do
    let data := ABI.calldata IPrice.read.sig ()
    let (first, _) ← staticCall target data (.request 2000)
    let (again, _) ← staticCall target data (.request 2000)
    requireElse (first == again) (panicWith 0x01)
    let (full, _) ← staticCall target data (.request 40000)
    let (last, _) ← staticCall target data (.request 2000)
    requireElse (full && last) (panicWith 0x01)
    return first
  probe target := do
    -- The caller has one wei. No child runs when it tries to pay two.
    let insufficient ← trySendEther target 2
    let sent ← trySendEther target 1 (.request 0)
    let set := ABI.calldata IPrice.write.sig (Expr.const (τ := .u256) 9)
    let low ← rawCall target set (gas := .request 100)
    let high ← rawCall target set (gas := .request 40000)
    let left ← delegateCall target set (.request 100)
    let right ← delegateCall target set (.request 40000)
    requireElse (!insufficient && sent && !low && high && !left && right) (panicWith 0x01)
    return (← PriceState.store.current.load) + (← (IPrice.Handle.mk target).read)
  limited target := (IPrice.read.sig.withGas (.request 1)).invoke target
  nested target := (IClient.Handle.mk self).warmed target

def buyer : Contract := client.module.deployed "Client" (layout := .use PriceState.layout)

/-- The first two identical reads are cold unless the access list warmed
the key. The third succeeds and warms the fourth. A reverted child must
not make its own storage access warm for the next sibling. -/
def grantsByFrame : Test := both "nested, repeated, delegated and paid gas grants" fun share => do
  let net ← Net.new.deploy priced alice 108 () (share := share)
  let net ← net.deploy buyer alice 109 () (share := share)
  let net := net.fund 109 1
  let _ ← step net 109 IClient.warmed.sig (108, ()) (words [0]) (gasSensitive := true)
  let _ ← step net 109 IClient.warmed.sig (108, ()) (words [1])
    (access := [(108, [6])]) (gasSensitive := true)
  let _ ← step net 109 IClient.nested.sig (108, ()) (words [0]) (gasSensitive := true)
  let _ ← step net 109 IClient.limited.sig (108, ()) (.reverted .empty) (gasSensitive := true)
  let after ← step net 109 IClient.probe.sig (108, ()) (words [18]) (gasSensitive := true)
  expect "CALL writes to the target" (after.world.sload 108 6) 9
  expect "DELEGATECALL writes to the client" (after.world.sload 109 6) 9
  expect "the stipend funded the receiver" (after.chain.balance 108) 1

def tests : List Test := [buffers, loops, callbacks, native, exhausted, wrongGrant, grantsByFrame]

end Tests.Combinations.Calls
