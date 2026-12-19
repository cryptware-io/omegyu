import Omegyu.Dsl.Deriving.Interface

/-!
# Two-step ownership

The owner nominates a successor. Only the current nominee can accept.
Another nomination replaces the previous one, and zero cancels it.
Renouncing clears both roles. Zero can never exercise either role.
-/

namespace Omegyu.Std

structure IOwnable where
  owner : View Address
  pendingOwner : View Address
  transferOwnership (newOwner : Address) : Call Unit
  acceptOwnership : Call Unit
  renounceOwnership : Call Unit
  deriving Interface

namespace Ownable

open Omegyu.Dsl

/-- Both authorities have their own locations. Authorization checks use
each address as a standalone role, including inside a larger record. -/
structure State where
  owner : AtSlot 0 Address
  pendingOwner : AtSlot 1 Address
  deriving Storable

inductive Event where
  | OwnershipTransferred (previousOwner newOwner : Indexed Address)
  | OwnershipTransferStarted (previousOwner newOwner : Indexed Address)
  deriving Events

inductive Error where
  | OwnableUnauthorizedAccount (account : Address)
  | OwnableInvalidOwner (owner : Address)
  deriving Errors

/-- Use in the constructor. A freshly created account has no pending owner. -/
def init : Action.On State [Address] Unit := fun o admin => do
  require admin != 0 else Error.revert (.OwnableInvalidOwner admin)
  o.owner ≔ admin
  Event.emit (.OwnershipTransferred 0 admin)

def requireAccount : Action.On Address [] Unit := fun role => do
  let current ← role.load
  require caller != 0 && caller == current else Error.revert (.OwnableUnauthorizedAccount caller)

def onlyOwner : Action.On State [] Unit := fun o => requireAccount o.owner

def transferOwnership : IOwnable.transferOwnership.On State := fun o next => do
  onlyOwner o
  o.pendingOwner ≔ next
  Event.emit (.OwnershipTransferStarted caller next)

@[evm_simp] private def changeOwner : Action.On State [Address, Address] Unit := fun o previous next => do
  o.pendingOwner ≔ 0
  o.owner ≔ next
  Event.emit (.OwnershipTransferred previous next)

def acceptOwnership : IOwnable.acceptOwnership.On State := fun o => do
  requireAccount o.pendingOwner
  changeOwner o (← o.owner.load) caller

def renounceOwnership : IOwnable.renounceOwnership.On State := fun o => do
  onlyOwner o
  changeOwner o caller 0

def impl (o : StoreOf State) : IOwnable.Impl where
  owner := o.owner.load
  pendingOwner := o.pendingOwner.load
  transferOwnership := transferOwnership o
  acceptOwnership := acceptOwnership o
  renounceOwnership := renounceOwnership o

def module {ι : Operand} (o : StoreOf State) : Module ι := (impl o).module

end Ownable
end Omegyu.Std
