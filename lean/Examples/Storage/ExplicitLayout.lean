import Omegyu.Dsl.Budgets
import Omegyu.Dsl.Deriving.Interface
import Omegyu.Dsl.Packing

/-!
# A running total with an explicit storage layout

Each call to `add` updates the lifetime total and the current transaction's
subtotal. A batcher can read the subtotal in a later call in the same
transaction. The EVM clears it when the transaction ends.
-/

namespace Examples.ExplicitLayout

open Omegyu Omegyu.Dsl Omegyu.Std

structure ITotals where
  add (amount : U128) : Call Unit
  total : View U128
  subtotal : View U128
  deriving Interface

-- Offsets count from the low bit. Leave bits 64 through 127 free.
structure Totals where
  count : U64
  total : AtBit 128 U128
  deriving Storable

structure State where
  lifetime : AtNamespace "example.totals" Totals
  batch : AtSlot 7 Totals .transient
  deriving Storage

def record : Action.On Totals [U128] Unit := fun s amount => do
  s.count += 1
  s.total += amount

def impl : ITotals.Impl where
  add amount := do
    record State.store.lifetime amount
    record State.store.batch amount
  total := State.store.lifetime.total.load
  subtotal := State.store.batch.total.load

def contract : Contract :=
  impl.module.deployed "Totals"

def certified := certify_contract contract [
  .method ITotals.add.sig (.total 22_700) ]

end Examples.ExplicitLayout
