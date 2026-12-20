import Tests.Combinations.Calls

/-! # Factory installation, immutable reads and payable dispatch in one transaction -/

namespace Tests.Combinations.Install

open Omegyu Omegyu.Dsl Omegyu.Check
open Calls (IQuery service)

structure Ticket where
  factory : Address
  size : U256
  endowment : U256
  deriving Value

structure Totals where
  receipts : U256
  deriving Storage

structure IChild where
  ticket : View Ticket
  credit : Payable Unit
  received : View U256
  deriving Interface

def start : Constructor [Address, Bytes] Ticket := fun peer data => do
  let count ← (IQuery.Handle.mk peer).size data
  let (ok, result) ← staticCall peer (ABI.calldata IQuery.who.sig ())
  requireElse (ok && result == ABI.encode self && count != 0) (panicWith 0x01)
  return .mk caller count callvalue

def childImpl : IChild.Impl.Given Ticket where
  ticket := immutable
  credit := do
    let t ← immutable
    requireElse (callvalue ≤ t.size) (panicWith 0x01)
    Totals.store.receipts += callvalue
  received := Totals.store.receipts.load

def child : Contract :=
  childImpl.module.deployed "Child" start (ctorPayable := true)
    (receive := Receiver.ofCode childImpl.credit) (layout := .use Totals.layout)

structure IFactory where
  launch (image : Bytes) (salted cancel : Bool) : Payable Address
  deriving Interface

/-- Only the registered test images run here. The factory reads a newly created
child before returning its address and can revert after a successful payment. -/
def factoryImpl : IFactory.Impl where
  launch image salted cancel := do
    let dest ← if salted then create2 image 42 callvalue else create image callvalue
    if dest == 0 then return 0
    let t ← (IChild.Handle.mk dest).ticket
    requireElse (t.factory == self && t.endowment == callvalue) (panicWith 0x01)
    (IChild.credit.sig.paying 1 (.request 60000)).exec dest
    requireElse (!cancel) (panicWith 0x12)
    return dest

def factory : Contract := factoryImpl.module.deployed "Factory"

structure IPayer where
  route (target : Address) : Payable U256
  deriving Interface

/-- The first transfer uses the receiver. The second uses a selector.
A typed failure must undo both transfers, including the receiver's write. -/
def payerImpl : IPayer.Impl where
  route target := do
    let ok ← rawCall target (raw []) 1
    requireElse ok (panicWith 0x01)
    (IChild.credit.sig.paying (callvalue - 1) (.withStipend 60000)).exec target
    (IChild.Handle.mk target).received

def payer : Contract := payerImpl.module.deployed "Payer"

def creation : Test := both "CREATE and CREATE2 with a static call in init code" fun share => do
  let net ← (Net.new.fund alice 100).deploy service alice 121 () (share := share)
  let net ← net.deploy factory alice 122 () (share := share)
  let net := net.fund 122 1
  for n in [0, 1, 32, 33] do
    let (net, image) ← net.prepare child (121, payload n, ()) share
    for salted in [false, true] do
      let address := Evm.Creation.address 122 1 image (if salted then some 42 else none)
      let launch := fun cancel => (image.data.toList, salted, cancel, ())
      if n == 0 then
        let failed ← step net 122 IFactory.launch.sig (launch false) (words [0]) 5
        expect "failed child nonce" (failed.world.account 122).nonce 2
        expect "failed child endowment" (failed.chain.balance 122) 6
        expect "failed child code" (failed.world.account address).code.size 0
      else
        let cancelled ← step net 122 IFactory.launch.sig (launch true) (panic 0x12) 5
        expect "cancelled nonce" (cancelled.world.account 122).nonce 1
        expect "cancelled payment" (cancelled.chain.balance alice) 100
        let live ← step cancelled 122 IFactory.launch.sig (launch false) (words [address.toWord]) 5
        let live ← step live address IChild.ticket.sig () (words [122, BitVec.ofNat 256 n, 5])
        let live ← step live address IChild.received.sig () (words [1])
        expect "child balance" (live.chain.balance address) 6
        if salted then
          let dup ← step live 122 IFactory.launch.sig (launch false) (words [0])
          expect "collision preserves child balance" (dup.chain.balance address) 6

def payments : Test := both "receiver and typed payment revert together" fun share => do
  let net ← (Net.new.fund alice 100).deploy service alice 121 () (share := share)
  let net ← net.deploy child alice 123 (121, payload 4, ()) (share := share)
  let net ← net.deploy payer alice 124 () (share := share)
  let net ← step net 124 IPayer.route.sig (123, ()) (words [5]) 5
  let net ← step net 124 IPayer.route.sig (123, ()) (panic 0x01) 6
  let net ← step net 123 IChild.received.sig () (words [5])
  let net ← step net 124 IPayer.route.sig (123, ()) (words [6]) 1
  expect "retained payment" (net.world.account 123).balance 6
  expect "payer holds nothing" (net.world.account 124).balance 0
  expect "caller charged once per success" (net.world.account alice).balance 94

def tests : List Test := [creation, payments]

end Tests.Combinations.Install
