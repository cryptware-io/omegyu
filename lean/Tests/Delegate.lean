import Omegyu
import Omegyu.Check
import Tests.Unit

/-!
# Delegation with a shared layout

Two fixtures use the same roots. The host writes both regions before
it invokes the implementation, then reads them again in the same frame.
The unrestricted destination here is for testing. A deployed host must
authorize the code that can act on its behalf. Replacing delegateCall
with rawCall breaks the inventory proof below.
-/

namespace Tests.Delegate

open Omegyu Omegyu.Dsl Omegyu.Check

structure Shared where
  saved : AtSlot 7 U256
  temporary : AtSlot 7 U256 .transient
  deriving Storage

inductive Event where
  | Applied (sender : Indexed Address) (account : Indexed Address) (amount : U256)
  deriving Events

structure ILogic where
  update (delta : U256) : Payable Unit
  deriving Interface

def logic : ILogic.Impl where
  update delta := do
    Shared.store.saved += delta
    Shared.store.temporary += callvalue
    Event.emit (.Applied caller self callvalue)
    requireElse (delta != 9) (panicWith 0x01)

def implementation : Contract :=
  logic.module.deployed "DelegateLogic" (layout := .use Shared.layout)

structure Observation where
  success : Bool
  saved : U256
  temporary : U256
  deriving Value

structure IHost where
  run (target : Address) (payload : List UInt8) : Payable Observation
  deriving Interface

def host : IHost.Impl where
  run target payload := do
    Shared.store.saved += 10
    Shared.store.temporary += 20
    let success ← delegateCall target payload
    let saved ← Shared.store.saved.load
    let temporary ← Shared.store.temporary.load
    return Observation.Expr.mk success saved temporary

def contract : Contract :=
  host.module.deployed "DelegateHost" (layout := .use Shared.layout)

example : contract.calls = [.delegate] ∧ contract.pays = true := by decide +kernel

def scenario : Test :=
  { name := "DELEGATECALL keeps sender and value, shares both regions and rolls back a failed frame"
    check := do
      let alice : Address := 0xa11ce
      let proxy : Address := 0x123
      let target : Address := 0xabc
      let payload := fun n => (calldata ILogic.update.sig.name [.u256] [n]).data.toList
      let net ← (Net.new.fund alice 100).deploy implementation alice target ()
      let net ← net.deploy contract alice proxy ()
      let (net, ok) ← net.call alice proxy IHost.run.sig (target, payload 3, ()) 5
      expect "updated host" ok (.returned (wordBytes [1, 13, 25]))
      expect "implementation storage" (net.world.sload target 7) 0
      expect "implementation balance" (net.world.account target).balance 0
      expect "host balance" (net.world.account proxy).balance 5
      let some log := net.world.logs[0]? | throw "missing delegated event"
      expect "event emitted at host" log.address proxy
      expect "sender and account" (log.topics.drop 1) [alice.toWord, proxy.toWord]
      expect "inherited value" log.data (wordBytes [5])
      let (net, failed) ← net.call alice proxy IHost.run.sig (target, payload 9, ()) 7
      expect "child revert" failed (.returned (wordBytes [0, 23, 20]))
      expect "rolled back log" net.world.logs.size 1
      expect "retained ether" (net.world.account proxy).balance 12
      let (net, absent) ← net.call alice proxy IHost.run.sig (0x999, [], ())
      expect "empty code" absent (.returned (wordBytes [1, 33, 20]))
      let (_, short) ← net.call alice proxy IHost.run.sig (target, [0x01], ())
      expect "invalid input" short (.returned (wordBytes [0, 43, 20])) }

end Tests.Delegate
