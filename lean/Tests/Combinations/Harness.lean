import Omegyu
import Omegyu.Check
import Omegyu.Evm.Gas.Transaction
import Omegyu.Evm.Prague.Precompile.Law
import Tests.Unit

/-! # Shared inputs and observations for compiler composition tests -/

namespace Tests.Combinations

open Omegyu Omegyu.Check

def alice : Address := 0xa11ce
def bob : Address := 0xb0b

/-- Both pipelines optimize. Only the first outlines repeated code. -/
def both (name : String) (scenario : Bool → Except String Unit) : Test :=
  { name, check := do
      for share in [true, false] do
        (scenario share).mapError fun reason => s!"share={share}: {reason}" }

def words (xs : List U256) : Ended := .returned (wordBytes xs)

def encoded (τ : Ty) (x : τ.denote) : Ended :=
  words (Values.encode [τ] (x, ()))

def panic (n : Nat) : Ended := .reverted (Failure.panic n).data

/-- Replay one call as a metered Prague transaction from the same initial world.
The limit funds these test inputs. It is not a certified gas ceiling. -/
def metered (net : Net) (target : Address) (sig : Sig) (args : Values sig.params)
    (answer : Ended) (value : U256 := 0) (sender : Address := alice)
    (tx : Evm.Transaction := {}) : Except String Unit := do
  let envelope : Evm.Gas.Envelope :=
    { sender, to := some target, value, tx, gas := 3_000_000
      data := (Request.method sig (Values.encode sig.params args)).data }
  let .ok receipt := Evm.Gas.transact Evm.Prague.Precompile.table.oracle envelope
      net.chain.toBlock net.world | throw s!"{sig.name} at {target}: no Prague receipt"
  let result ← match receipt.answer with
    | ⟨_, .returned out .., _⟩ => pure (Ended.returned out)
    | ⟨_, .reverted out, _⟩ => pure (Ended.reverted out)
    | ⟨_, .failed why, _⟩ => throw s!"{sig.name} at {target}: exceptional halt {repr why}"
  expect s!"metered {sig.name} at {target}" result answer

/-- Keep the resulting network so a later read also checks the effects of the call. -/
def step (net : Net) (target : Address) (sig : Sig) (args : Values sig.params)
    (answer : Ended) (value : U256 := 0) (sender : Address := alice)
    (tx : Evm.Transaction := {}) : Except String Net := do
  let (after, got) ← net.call sender target sig args value tx
  expect s!"{sig.name} at {target}" got answer
  metered net target sig args answer value sender tx
  return after

/-- Distinct bytes expose shifts, padding and reuse of earlier buffers. -/
def payload (n : Nat) : Bytes := (List.range n).map fun i => UInt8.ofNat (17 + i * 23)

def sizes : List Nat := [0, 1, 3, 4, 31, 32, 33, 63, 64, 65, 129]

end Tests.Combinations
