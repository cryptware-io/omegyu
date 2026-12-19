import Omegyu.Dsl.Budgets
import Omegyu.Std.ERC.UUPS

/-! # An owner-operated counter and a storage-compatible upgrade -/

namespace Examples.Upgradeable

open Omegyu Omegyu.Dsl Omegyu.Std

structure ICounter where
  count : View U256
  increment : Call Unit
  deriving Interface

structure IReset where
  reset : Call Unit
  migrateV2 (extra : U256) : Call Unit
  deriving Interface

structure Counter where
  count : U256
  deriving Storage

def counter : ICounter.Impl where
  count := Counter.store.count.load
  increment := do
    UUPS.onlyOwner
    Counter.store.count += 1

def toV2 : Initializable.Migration := ⟨1, 2, by decide⟩

def credit : Action [U256] Unit := fun extra => do
  Counter.store.count += extra

def extension : IReset.Impl.Given UUPS.Self where
  reset := do
    UUPS.onlyOwner
    Counter.store.count ≔ 0
  migrateV2 extra := UUPS.migrate toV2 (credit extra)

def first : Contract :=
  UUPS.owned "CounterV1" counter.module Counter.layout

def revision : UUPS.Revision first where
  contract := UUPS.owned "CounterV2" (counter.module ++ extension.module) Counter.layout

def certifiedFirst := certify_equations first [
  .method ICounter.increment.sig (.total 24_500),
  .method IUUPS.upgradeToAndCall.sig (.memory { fixed := 40_725, rate := 6, stack := 13 }) ]

def certified := certify_equations revision.contract [
  .method ICounter.increment.sig (.total 24_500),
  .method IReset.migrateV2.sig (.total 70_000),
  .method IUUPS.upgradeToAndCall.sig (.memory { fixed := 40_758, rate := 6, stack := 13 }) ]

end Examples.Upgradeable
