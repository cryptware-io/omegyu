import Examples.Access.ManagedToken
import Omegyu.Check
import Omegyu.Std.Security.Lock.Law
import Tests.ManagedToken

/-!
# The entry lock, compiled

The managed token under the lock's policies.  The policy is applied to the
finished contract, so the checks here are that nothing but the lock
changed, that compiled code and meaning still agree, and that with the lock
held every method the policy covers reverts with `Reentered` on both sides.
-/

namespace Tests.Lock

open Omegyu Omegyu.Check Omegyu.Std

/-- The managed token with every method under the lock. -/
def guarded : Contract := Examples.ManagedToken.contract.around Lock.all

/-- The managed token with the methods that may write under the lock. -/
def guardedWrites : Contract := Examples.ManagedToken.contract.around Lock.mutations

/-- The policy changes no method's name, parameters, result or mutability. -/
example : guarded.methods.map (fun m => (m.name, m.params, m.result, m.mutability))
    = Examples.ManagedToken.contract.methods.map
        (fun m => (m.name, m.params, m.result, m.mutability)) := rfl

/-- The lock is placed in transient storage, and the token's roots stay
where they were. -/
example : guarded.layout.placed
    = Examples.ManagedToken.contract.layout.placed ++
        [⟨Lock.default.decl, Layout.namespaceSlot Lock.default.name⟩] := rfl

/-- No method of the guarded contract runs while the lock is held: the
library's law, with nothing proved here about the individual methods. -/
example : guarded.All (Lock.Refused Lock.default) :=
  Lock.contract_all_refused Lock.default _ _ _ _ _

/-! A handler that writes, or that emits an event, is not a view: the proof
a view carries stops at the statement that is not read-only. -/

/--
error: could not synthesize default value for parameter 'reads' using tactics
---
error: unsolved goals
case a
a✝ : Mutability.view = Mutability.view
x✝ : Ty.u256.denote
⊢ (Stmt.store (ERC20.State.At.totalSupply ERC20.state) (Expr.var x✝)).ReadOnly
-/
#guard_msgs (whitespace := lax) in
example : Method := .view "set" [.u256] .bool fun amount => open Omegyu.Dsl in do
  ERC20.state.totalSupply ≔ amount
  return true

/--
error: could not synthesize default value for parameter 'reads' using tactics
---
error: unsolved goals
case a
a✝ : Mutability.view = Mutability.view
⊢ (Stmt.emit Pausable.Event.Paused.decl (caller, ())).ReadOnly
-/
#guard_msgs in
example : Method := .view "ping" [] .bool (open Omegyu.Dsl in do
  Pausable.Event.emit (.Paused caller)
  return true)

open Tests.ManagedToken

def deployed (contract : Contract) : Except String Deployed :=
  deploy contract alice token (wordBytes [word 0xad, word 1000])

/-- The contract as it is inside a method that holds the lock. -/
def held (contract : Contract) (d : Deployed) : Except String Deployed :=
  match contract.layout.base? Lock.default.decl with
  | none => .error "the layout does not place the lock"
  | some base =>
    .ok { d with
      world := { d.world with
        transient := d.world.transient.insert (d.address, BitVec.ofNat 256 base) 1 }
      state := d.state.set Lock.default.place true }

def reentered : Ended := failed Lock.Error.Reentered.decl []

def generated : Test :=
  { name := "lock: compiled code and meaning agree on 1500 generated calls of the guarded token"
    check := do
      let mut d ← deployed guarded
      let mut g : Gen := ⟨7073⟩
      let mut returns := 0
      let mut reverts := 0
      for _ in [0:1500] do
        let ((sender, data), g') := generate g
        g := g'
        let (d', ended) ← call d sender data
        d := d'
        match ended with
        | .returned _ => returns := returns + 1
        | .reverted _ => reverts := reverts + 1
      unless returns ≥ 300 ∧ reverts ≥ 300 do
        throw s!"{returns} calls returned and {reverts} reverted" }

/-- A typed probe for each installed method, checked in dispatch order. -/
structure Probe where
  sig : Sig
  args : Values sig.params

def everyMethod : List Probe :=
  [ ⟨IERC20.totalSupply.sig, ()⟩,
    ⟨IERC20.balanceOf.sig, (alice, ())⟩,
    ⟨IERC20.allowance.sig, (alice, bob, ())⟩,
    ⟨IERC20.transfer.sig, (bob, 1, ())⟩,
    ⟨IERC20.approve.sig, (bob, 1, ())⟩,
    ⟨IERC20.transferFrom.sig, (admin, bob, 0, ())⟩,
    ⟨IERC20Metadata.name.sig, ()⟩,
    ⟨IERC20Metadata.symbol.sig, ()⟩,
    ⟨IERC20Metadata.decimals.sig, ()⟩,
    ⟨IMint.mint.sig, (bob, 1, ())⟩,
    ⟨IOwnable.owner.sig, ()⟩,
    ⟨IOwnable.pendingOwner.sig, ()⟩,
    ⟨IOwnable.transferOwnership.sig, (bob, ())⟩,
    ⟨IOwnable.acceptOwnership.sig, ()⟩,
    ⟨IOwnable.renounceOwnership.sig, ()⟩,
    ⟨IPausable.paused.sig, ()⟩,
    ⟨IPausable.pause.sig, ()⟩,
    ⟨IPausable.unpause.sig, ()⟩ ]

example : everyMethod.map Probe.sig = guarded.methods.map Method.sig := rfl

def refusedAll : Test :=
  { name := "lock: with the lock held, every method under `all` reverts with Reentered"
    check := do
      let d ← held guarded (← deployed guarded)
      for probe in everyMethod do
        let (_, ended) ← call d admin (ManagedToken.encode probe.sig probe.args)
        expect probe.sig.name ended reentered }

def refusedWrites : Test :=
  { name := "lock: with the lock held, under `mutations` writes revert and views answer"
    check := do
      let d ← held guardedWrites (← deployed guardedWrites)
      for probe in everyMethod do
        let (_, ended) ← call d admin (ManagedToken.encode probe.sig probe.args)
        if probe.sig.view then
          match ended with
          | .returned _ => pure ()
          | .reverted _ => throw s!"{probe.sig.name}: a view reverted"
        else expect probe.sig.name ended reentered }

def released : Test :=
  { name := "lock: a method that returns leaves the lock free, one that reverts never held it"
    check := do
      let d ← deployed guarded
      let slot := (guarded.layout.base? Lock.default.decl).getD 0
      let (d, r) ← call d alice (transfer 0xb0b 0)
      expect "a transfer" r (returned [word 1])
      expect "the lock after a transfer"
        (d.world.transient.getD (d.address, BitVec.ofNat 256 slot) 0) (word 0)
      expect "the lock in the model" (d.state.get Lock.default.place) false
      let (d, _) ← call d bob (mint 0xb0b 1)
      expect "the lock after a revert"
        (d.world.transient.getD (d.address, BitVec.ofNat 256 slot) 0) (word 0) }

def tests : List Test := [generated, refusedAll, refusedWrites, released]

end Tests.Lock
