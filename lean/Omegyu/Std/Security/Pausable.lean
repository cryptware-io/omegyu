import Omegyu.Dsl.Deriving.Interface

/-!
# A pause

A switch that stops what is guarded by `whenNotPaused`.  Who may turn it is
left open: the module takes the guard of its two methods.
-/

namespace Omegyu.Std

/-- The methods of a contract that can be paused. -/
structure IPausable where
  /-- Whether the contract is paused. -/
  paused : View Bool
  /-- Pauses the contract. -/
  pause : Call Unit
  /-- Resumes the contract. -/
  unpause : Call Unit
  deriving Interface

end Omegyu.Std

namespace Omegyu.Std.Pausable

open Omegyu.Dsl

/-- The pause's events. -/
inductive Event where
  | Paused (account : Address)
  | Unpaused (account : Address)
  deriving Events

/-- The pause's errors, as OpenZeppelin's `Pausable` reverts with them. -/
inductive Error where
  | EnforcedPause
  | ExpectedPause
  deriving Errors

variable {ι : Operand} {V : Ty → Type}

/-- Goes on only while the flag at `p` says the contract is not paused. -/
def whenNotPaused : Action.On Bool [] Unit := fun p => do
  let stopped ← p.load
  require !stopped else Error.revert .EnforcedPause

/-- Goes on only while the contract is paused. -/
def whenPaused : Action.On Bool [] Unit := fun p => do
  let stopped ← p.load
  require stopped else Error.revert .ExpectedPause

/-- Pauses, when `auth` lets the caller. -/
def pause (p : Store V Bool) (auth : Code V ι Unit) : Code V ι Unit := do
  auth
  whenNotPaused p
  p ≔ true
  Event.emit (.Paused caller)

/-- Resumes, when `auth` lets the caller. -/
def unpause (p : Store V Bool) (auth : Code V ι Unit) : Code V ι Unit := do
  auth
  whenPaused p
  p ≔ false
  Event.emit (.Unpaused caller)

/-- The pause's methods, with the flag at `p`, guarded by `auth`. -/
def impl (p : StoreOf Bool) (auth : Action [] Unit) :
    IPausable.Impl where
  paused := p.load
  pause := pause p auth
  unpause := unpause p auth

/-- The pause's methods, with the flag at `p`, guarded by `auth`. -/
def module (p : StoreOf Bool) (auth : Action [] Unit) :
    Module ι :=
  (impl p auth).module

end Omegyu.Std.Pausable
