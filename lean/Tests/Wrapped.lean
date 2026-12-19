import Examples.Assets.Wrapped.Laws
import Omegyu.Check
import Tests.Unit

/-!
# Wrapped ether among other accounts

The contract with depositors that hold ether and a contract that withdraws
again when it is paid.  Each scenario is run twice: by Lean's kernel on the
contracts' meaning, where what it computes is a theorem, and on compiled
code against the meaning, transaction by transaction, the ether every
account holds included.

The same attack is run on three contracts: one that pays before it debits,
which is drained; the contract without its lock, where the second
withdrawal finds the caller debited; and the contract, where it finds the
lock.
-/

namespace Tests.Wrapped

open Omegyu Omegyu.Dsl Omegyu.Std Omegyu.Check Examples

/-! ## A contract that pays before it debits -/

namespace Careless

open Wrapped (state) in
def withdraw : Wrapped.IWrapped.withdraw.Handler := fun amount => do
  let held ← state.balances[caller].load
  require amount ≤ held else Wrapped.Error.revert (.InsufficientBalance held amount)
  sendEther caller amount
  state.balances[caller] ≔ held - amount

/-- The contract with this `withdraw` in place of its own. -/
def contract : Contract :=
  { Wrapped.impl with withdraw }.module.deployed "CarelessWrapped"
    (receive := Receiver.ofCode Wrapped.impl.deposit)

end Careless

/-! ## A depositor that withdraws again when it is paid -/

namespace Attacker

/-- The attacker's methods. -/
structure IAttacker where
  /-- Deposits the ether it is called with. -/
  prime : Payable Unit
  /-- Withdraws, and once more from inside the payment. -/
  attack (amount : U256) : Call Unit
  deriving Interface

/-- The contract it attacks, and the withdrawals left. -/
structure State where
  target : Address
  rounds : U256
  deriving Storable

def state : StoreOf State := Store.root _

/-- The contract it attacks. -/
def target : CodeOf Wrapped.IWrapped.Handle := do return ⟨← state.target.load⟩

def own : IAttacker.Impl where
  prime := do ((← target).paying callvalue).deposit
  attack amount := do
    state.rounds ≔ 1
    (← target).withdraw amount

/-- Paid, it withdraws as much again while a round is left. -/
def onEther : Action [] Unit := do
  let left ← state.rounds.load
  whenever (Expr.lt 0 left) do
    state.rounds ≔ left - 1
    (← target).withdraw callvalue

def contract : Contract :=
  let ctor : Action [Address] Unit := fun wrapped => do state.target ≔ wrapped
  own.module.deployed "Attacker" ctor (receive := Receiver.ofCode onEther)

end Attacker

/-! ## The scenarios -/

def alice : Address := 0xa11ce
def bob : Address := 0xb0b
def mallory : Address := 0xbad
def wrapped : Address := 0xe7e7
def attacker : Address := 0xa77ac

def word (n : Nat) : U256 := BitVec.ofNat 256 n

/-- A transaction: who sends it, to which account, with how much ether,
and what it asks. -/
structure Tx where
  sender : Address
  target : Address
  value : Nat := 0
  request : Request := .ether

abbrev deposit : Sig := Wrapped.IWrapped.deposit.sig
abbrev withdraw : Sig := Wrapped.IWrapped.withdraw.sig
abbrev balanceOf : Sig := Wrapped.IWrapped.balanceOf.sig
abbrev totalSupply : Sig := Wrapped.IWrapped.totalSupply.sig

/-- A depositor deposits by a call and by sending ether alone, then
withdraws. -/
def honest : List Tx :=
  [ { sender := alice, target := wrapped, value := 300, request := .method deposit [] },
    { sender := alice, target := wrapped, value := 100 },
    { sender := alice, target := wrapped, request := .method withdraw [word 150] } ]

/-- A depositor and the attacker deposit; the attacker withdraws its 100
and, from inside the payment, 100 more. -/
def attack : List Tx :=
  [ { sender := alice, target := wrapped, value := 400, request := .method deposit [] },
    { sender := mallory, target := attacker, value := 100,
      request := .method Attacker.IAttacker.prime.sig [] },
    { sender := mallory, target := attacker,
      request := .method Attacker.IAttacker.attack.sig [word 100] } ]

/-! ### Computed by the kernel -/

/-- A contract to run a scenario on: how it is deployed on each side. -/
structure Candidate where
  onChain : Chain → Except Failure Chain
  onNet : Net → Except String Net

/-- The contract. -/
def guarded : Candidate where
  onChain chain := chain.deploy Wrapped.contract wrapped alice ()
  onNet net := net.deploy Wrapped.contract alice wrapped ()

private def unlocked : Contract :=
  Wrapped.impl.module.deployed "Wrapped" (receive := Receiver.ofCode Wrapped.impl.deposit)

/-- The contract without its lock. -/
def unguarded : Candidate where
  onChain chain := chain.deploy unlocked wrapped alice ()
  onNet net := net.deploy unlocked alice wrapped ()

/-- The contract that pays before it debits. -/
def careless : Candidate where
  onChain chain := chain.deploy Careless.contract wrapped alice ()
  onNet net := net.deploy Careless.contract alice wrapped ()

/-- The two contracts deployed, with the given wrapped ether, and two
accounts holding ether. -/
def deployed (candidate : Candidate) : Except Failure Chain := do
  let chain := (({} : Chain).fund alice 1000).fund mallory 100
  let chain ← candidate.onChain chain
  chain.deploy Attacker.contract attacker mallory (wrapped, ())

/-- The chain after some transactions, each of which must succeed. -/
def run (chain : Chain) : List Tx → Except Failure Chain
  | [] => .ok chain
  | tx :: rest =>
    match chain.transact tx.sender tx.target tx.request (word tx.value) with
    | .ok (_, chain) => run chain rest
    | .error failure => .error failure

/-- The ether of the depositor, the contract and the attacker, then what
the contract owes the depositor and the attacker. -/
def observe (chain : Chain) : U256 × U256 × U256 × U256 × U256 :=
  let owed := ((chain.state wrapped).root Wrapped.State).balances
  (chain.balance alice, chain.balance wrapped, chain.balance attacker, owed alice, owed attacker)

/-- Deposits of 300 and 100 and a withdrawal of 150 leave 250 in the
contract, owed to the depositor. -/
example : ((deployed guarded >>= (run · honest)).map observe)
    = .ok (750, 250, 0, 250, 0) := by decide +kernel

/-- The contract that pays before it debits pays the attacker twice for
what it was owed once: 200 wei leave for a credit of 100, and the 300 left
no longer cover the 400 owed to the depositor. -/
example : ((deployed careless >>= (run · attack)).map observe)
    = .ok (600, 300, 200, 400, 0) := by decide +kernel

/-- Without its lock the contract still debits before it pays: the second
withdrawal finds nothing owed, and the attack reverts. -/
example : ((deployed unguarded >>= (run · attack)).map observe)
    = .error (.error Wrapped.Error.TransferFailed.decl []) := by decide +kernel

/-- The contract refuses reentry. The paying frame reports its own
error in either case, independent of the recipient's failure bytes. -/
example : ((deployed guarded >>= (run · attack)).map observe)
    = .error (.error Wrapped.Error.TransferFailed.decl []) := by decide +kernel

/-! ### On compiled code -/

def net (candidate : Candidate) : Except String Net := do
  let net := ((Net.new.fund alice 1000).fund bob 500).fund mallory 100
  let net ← candidate.onNet net
  net.deploy Attacker.contract mallory attacker (wrapped, ())

/-- Sends transactions on both sides; how the last one ended. -/
def play (net : Net) (txs : List Tx) : Except String (Net × Ended) := do
  let mut net := net
  let mut last : Ended := .returned .empty
  for tx in txs do
    let (net', ended) ← net.transact tx.sender tx.target tx.request (word tx.value)
    net := net'
    last := ended
  return (net, last)

/-- What a view of a contract answers on both sides. -/
def ask (net : Net) (target : Address) (sig : Sig) (args : List U256) : Except String Ended := do
  return (← net.send alice target sig args).2

def returned (ws : List U256) : Ended := .returned (wordBytes ws)

def honestCompiled : Test :=
  { name := "wrapped: deposits and a withdrawal, compiled code against meaning"
    check := do
      let (net, ended) ← play (← net guarded) honest
      expect "the withdrawal" ended (returned [])
      expect "the depositor's ether" (net.world.account alice).balance (word 750)
      expect "the contract's ether" (net.world.account wrapped).balance (word 250)
      expect "what the depositor is owed"
        (← ask net wrapped balanceOf [word 0xa11ce]) (returned [word 250])
      expect "the supply" (← ask net wrapped totalSupply []) (returned [word 250])
      let (_, ended) ← net.send alice wrapped withdraw [word 251]
      expect "a withdrawal of more than is owed" ended
        (.reverted (Failure.error Wrapped.Error.InsufficientBalance.decl [word 250, word 251]).data)
      let (_, ended) ← net.send alice wrapped withdraw [word 1] (word 1)
      expect "ether sent to a method that takes none" ended (.reverted .empty)
      let (_, ended) ← net.pay bob wrapped (word 501)
      expect "more ether sent than the sender holds" ended (.reverted .empty) }

def drained : Test :=
  { name := "wrapped: the attack drains a contract that pays before it debits, on both sides"
    check := do
      let (net, ended) ← play (← net careless) attack
      expect "the attack" ended (returned [])
      expect "the attacker's ether" (net.world.account attacker).balance (word 200)
      expect "the contract's ether" (net.world.account wrapped).balance (word 300)
      expect "what the depositor is still owed"
        (← ask net wrapped balanceOf [word 0xa11ce]) (returned [word 400]) }

def debited : Test :=
  { name := "wrapped: without the lock, the attack reverts on the debited credit, on both sides"
    check := do
      let (_, ended) ← play (← net unguarded) attack
      expect "the attack" ended
        (.reverted (Failure.error Wrapped.Error.TransferFailed.decl []).data) }

def locked : Test :=
  { name := "wrapped: a rejected callback becomes TransferFailed, on both sides"
    check := do
      let (net, ended) ← play (← net guarded) attack
      expect "the attack" ended (.reverted (Failure.error Wrapped.Error.TransferFailed.decl []).data)
      expect "the attacker's ether" (net.world.account attacker).balance (word 0)
      expect "what the attacker is owed"
        (← ask net wrapped balanceOf [word 0xa77ac]) (returned [word 100]) }

/-- Transactions drawn from a seed: deposits by call and by ether alone,
withdrawals, views, and ether sent to a method that takes none. -/
def generated : Test :=
  { name := "wrapped: compiled code and meaning agree on 600 generated transactions"
    check := do
      let mut net ← net guarded
      let mut gen : Gen := ⟨20261212⟩
      let mut returns := 0
      let mut reverts := 0
      for _ in [0:600] do
        let (who, g) := gen.next 3
        let (what, g) := g.next 7
        let (amount, g) := g.next 260
        gen := g
        let sender := [alice, bob, mallory][who]!
        let step ←
          match what with
          | 0 => net.send sender wrapped deposit [] (word amount)
          | 1 => net.pay sender wrapped (word amount)
          | 2 | 3 => net.send sender wrapped withdraw [word amount]
          | 4 => net.send sender wrapped balanceOf [BitVec.ofNat 256 sender.toNat]
          | 5 => net.send sender wrapped totalSupply []
          | _ => net.send sender wrapped withdraw [word amount] (word (amount % 2))
        net := step.1
        match step.2 with
        | .returned _ => returns := returns + 1
        | .reverted _ => reverts := reverts + 1
      unless returns ≥ 150 ∧ reverts ≥ 100 do
        throw s!"{returns} transactions returned and {reverts} reverted: too few of one kind" }

def tests : List Test := [honestCompiled, drained, debited, locked, generated]

end Tests.Wrapped
