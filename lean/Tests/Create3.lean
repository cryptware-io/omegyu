import Omegyu.Check.Create3
import Omegyu.Dsl.Deriving.Interface
import Tests.Unit

/-! # CREATE3 addresses survive changes in code, arguments and value -/

namespace Tests.Create3

open Omegyu Omegyu.Check Omegyu.Dsl

structure IChild where
  configuration : View (Address × U256 × Bytes32)
  deriving Interface

def childImpl : IChild.Impl.Given (Ty.of (Address × U256 × Bytes32)) where
  configuration := immutable

def init : Constructor [Address, Bytes] (Ty.of (Address × U256 × Bytes32)) := fun owner data => do
  requireElse (owner != 0) (panicWith 1)
  return .cons caller (.cons (.cons callvalue (.cons data.keccak (.const ()))) (.const ()))

def child := childImpl.module.deployed "Child" init (ctorPayable := true)

structure IFactory where
  predict (salt : U256) : View Address
  typed (salt : U256) (owner : Address) (data : Bytes) : Payable Address
  direct (salt : U256) (input : Bytes) : Payable Address
  deriving Interface

def factory (blueprint : Blueprint child) : Contract :=
  let methods : IFactory.Impl := {
    predict salt := pure (Create3.atSalt self salt)
    typed salt owner data := (blueprint.paying callvalue).create3 salt owner data
    direct salt input := create3 input salt callvalue }
  methods.module.deployed "Spawner"

def scenario : Test :=
  { name := "CREATE3 typed and raw, collisions, relay caller, value and rollback"
    check := do
      let user : Address := 0xabc
      let host : Address := 0xdef
      let salt : U256 := 42
      let payload : Bytes := [1, 2, 3]
      let bp ← child.blueprint
      let net ← (Net.new.fund user 30).prepareCreate3
      let net ← net.deploy (factory bp) user host ()
      let (net, bytes) ← net.prepare child (user, payload, ())
      let (net, _) ← net.prepare child (0, payload, ())
      let target := Create3.predict host salt
      let relay := Create3.proxy host salt
      let (_, found) ← net.call user host IFactory.predict.sig (salt, ())
      expect "prediction" found (.returned (wordBytes [target.toWord]))
      let occupied ← net.deploy child user target (user, payload, ())
      let (_, failed) ← occupied.call user host IFactory.typed.sig (salt, user, payload, ())
      expect "occupied" failed
        (.reverted (Failure.error Create3.Error.AddressOccupied.decl []).data)
      let (net, bad) ← net.call user host IFactory.typed.sig (salt, 0, payload, ()) 3
      expect "constructor" bad
        (.reverted (Failure.error Create3.Error.DeploymentFailed.decl []).data)
      expect "value rollback" (net.chain.balance user) 30
      let (net, empty) ← net.call user host IFactory.direct.sig (salt, [], ())
      expect "empty" empty bad
      for typed in [true, false] do
        let (n, got) ← if typed then
          net.call user host IFactory.typed.sig (salt, user, payload, ()) 3
          else net.call user host IFactory.direct.sig (salt, bytes.data.toList, ()) 3
        expect "sender and salt" got found
        expect "funded" (n.chain.balance target) 3
        expect "no funds held by relay" (n.chain.balance relay) 0
        let (_, config) ← n.call user target IChild.configuration.sig ()
        let hash := U256.ofBytes (Keccak.hash ⟨payload.toArray⟩)
        expect "child" config (.returned (wordBytes [relay.toWord, 3, hash]))
        let (_, dup) ← n.call user host IFactory.direct.sig (salt, [], ())
        expect "same salt" dup
          (.reverted (Failure.error Create3.Error.RelayUnavailable.decl []).data) }

end Tests.Create3
