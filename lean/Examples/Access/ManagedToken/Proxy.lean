import Omegyu.Dsl.Arguments
import Examples.Access.ManagedToken
import Omegyu.Std.ERC.ERC1967Proxy.Creation

/-! # Fixed managed-token implementations and a CREATE3 factory

The factory deployer chooses the reviewed implementation. Each creator
owns an independent salt space. The initializer assigns both the supply
and administration to the creator. No proxy has an upgrade selector.
-/

namespace Examples.ManagedToken

open Omegyu Omegyu.Dsl Omegyu.Std

def proxy : RestrictedContract :=
  plan.module.deployed "ManagedTokenImpl" (layout := .proxy)
    |>.restrict

def certifiedProxy := certify_contract proxy limits

namespace Factory

structure IFactory where
  predict (creator : Address) (id : U256) : View Address
  issue (id amount : U256) : Call Address
  deriving Interface

inductive Error where
  | InvalidImplementation
  deriving Errors

def setup : Action [Address] Address := fun target => do
  require (← hasCode target) else Error.revert .InvalidImplementation
  return target

def salt : Formula [Address, U256] U256 := fun creator id =>
  (ABI.encode (creator, id)).keccak.asWord

def impl (image : ERC1967Proxy.Image) : IFactory.Impl where
  predict creator id := pure (Create3.atSalt self (salt creator id))
  issue id amount := do
    let token ← immutable Address
    image.create3 plan (salt caller id) token caller amount

def contract (image : ERC1967Proxy.Image) : Contract :=
  (impl image).module.deployed "TokenFactory" setup

def linked : Except String Contract := ERC1967Proxy.linked.map contract

def certified := certify_equations linked [
  .method IFactory.predict.sig (.total 2_349) ]

end Factory
end Examples.ManagedToken
