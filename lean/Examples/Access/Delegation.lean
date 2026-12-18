import Omegyu.Dsl.Budgets
import Omegyu.Dsl.Deriving.Interface
import Omegyu.Dsl.Packing
import Omegyu.Std.Security.Restricted

/-!
# Expiring permissions

Each principal controls their own grants. Consumers should derive a
scope from their address and the operation they authorize and consult
the registry at the point of use. Setting the deadline to zero revokes
the grant immediately. No list of delegates needs to be stored.
-/

namespace Examples.Delegation

open Omegyu Omegyu.Dsl Omegyu.Std

structure IDelegation where
  grant (operator : Address) (scope : Bytes32) (expiry : U256) : Call Unit
  allowed (principal operator : Address) (scope : Bytes32) : View Bool
  deriving Interface

structure Registry where
  grants : Address → Address → Bytes32 → U256
  deriving Storable

inductive Event where
  | Permission (principal operator : Indexed Address) (scope : Indexed Bytes32) (expiry : U256)
  deriving Events

def registry : StoreOf Registry := Store.root _

def impl : IDelegation.Impl where
  grant operator scope expiry := do
    registry.grants[caller][operator][scope] ≔ expiry
    Event.emit (.Permission caller operator scope expiry)
  allowed principal operator scope := do
    return timestamp < (← registry.grants[principal][operator][scope].load)

def contract : RestrictedContract :=
  impl.module.deployed "Delegation"
    |>.restrict

def certified := certify_contract contract [
  .method IDelegation.grant.sig (.total 24_600),
  .method IDelegation.allowed.sig (.total 2_500) ]

end Examples.Delegation
