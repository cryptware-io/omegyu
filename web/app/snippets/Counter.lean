import Omegyu.Dsl.Deriving.Interface
import Omegyu.Dsl.Packing
import Omegyu.Logic.Handler

namespace Counter

open Omegyu Omegyu.Dsl

structure API where
  -- Read a 256-bit unsigned integer.
  count : View U256
  -- Update the counter without returning a value.
  increment : Call Unit
  deriving Interface

structure State where
  -- This field survives the transaction.
  value : U256
  deriving Storage

def impl : API.Impl where
  count := State.store.value.load
  -- Revert if the sum cannot fit in U256.
  increment := do State.store.value += 1

def contract : Contract :=
  impl.module.deployed "Counter" (layout := .use State.layout)

/-- For every caller and starting state, count returns the stored
value and leaves the state unchanged. -/
theorem count_reads (c : Context) (s : Omegyu.State) :
    (contract.handler API.count.sig).run c s =
      .ok ((State.read s).value, s) := rfl

end Counter
