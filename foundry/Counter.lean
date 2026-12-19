import Omegyu.Dsl.Budgets
import Omegyu.Dsl.Deriving.Interface
import Omegyu.Dsl.Packing

namespace Counter

open Omegyu Omegyu.Dsl

structure API where
  count : View U256
  increment : Call Unit
  deriving Interface

structure State where
  value : U256
  deriving Storage

def setup : Constructor [U256] Unit := fun initial => do
  State.store.value ≔ initial

def impl : API.Impl where
  count := State.store.value.load
  increment := do State.store.value += 1

def contract : Contract :=
  impl.module.deployed "Counter" setup (layout := .use State.layout)

def certified := certify_contract contract [
  .method API.increment.sig (.total 22_300) ]

end Counter
