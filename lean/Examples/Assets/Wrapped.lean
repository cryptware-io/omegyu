import Omegyu.Dsl.Deriving.Interface
import Omegyu.Std.Security.Lock
import Omegyu.Dsl.Budgets

/-!
# Wrapped ether

Calling `deposit` or sending ether with empty calldata credits the sender.
A withdrawal debits the caller before sending ether. The recipient can
run code, so the same lock covers every method and the receiver.
-/

namespace Examples.Wrapped

open Omegyu Omegyu.Dsl Omegyu.Std

structure IWrapped where
  balanceOf (account : Address) : View U256
  totalSupply : View U256
  deposit : Payable Unit
  withdraw (amount : U256) : Call Unit
  deriving Interface

structure State where
  balances : Address → U256
  deriving Storable

inductive Error where
  | InsufficientBalance (held needed : U256)
  | TransferFailed
  deriving Errors

inductive Event where
  | Deposit (owner : Indexed Address) (amount : U256)
  | Withdrawal (owner : Indexed Address) (amount : U256)
  deriving Events

def state : StoreOf State := Store.root _

def impl : IWrapped.Impl where
  balanceOf account := state.balances[account].load
  totalSupply := etherOf self
  deposit := do
    state.balances[caller] += callvalue
    Event.emit (.Deposit caller callvalue)
  withdraw amount := do
    let held ← state.balances[caller].load
    require amount ≤ held else Error.revert (.InsufficientBalance held amount)
    state.balances[caller] ≔ held - amount
    sendEther caller amount (gas := .withStipend 20_000)
      (onFailure := some (Error.revert .TransferFailed))
    Event.emit (.Withdrawal caller amount)

def contract : Contract :=
  impl.module.deployed "Wrapped" (receive := Receiver.ofCode impl.deposit)
    |>.around Lock.all

def certified := certify_contract contract [
  .method IWrapped.deposit.sig (.total 24_100),
  .method IWrapped.withdraw.sig (.total 80_710) ]

end Examples.Wrapped
