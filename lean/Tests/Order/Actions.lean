import Omegyu.Check
import Omegyu.Dsl.Deriving.Interface
import Omegyu.Dsl.Packing
import Omegyu.Logic.Handler
import Tests.Unit

/-!
# Effects inside contract notation

Advancing the cursor makes a repeated or premature action observable.
Each case starts from the same deployment. Read the cells through the
compiled getter so a misplaced write is visible on both sides.

With passing controls, binding `advance` before the conjunction,
disjunction and guard broke `disabled`, `sufficient` and `accepted`
respectively. Repeating the key when loading and storing advanced the
cursor twice and broke the compiled `inlineKey` check.
-/

namespace Tests.Order.Actions

open Omegyu Omegyu.Dsl Omegyu.Check

structure Pair where
  low : U128
  high : U128
  deriving Storable

structure Book where
  cursor : U256
  amounts : U256 → U256
  scratch : AtSlot 0 (U256 → Pair) .transient
  deriving Storage

inductive Error where
  | TooHigh (n : U256)
  deriving Errors

structure API where
  inlineKey : Call Unit
  namedKey : Call Unit
  subtract : Call Unit
  overwrite : Call Unit
  packed : Call (U128 × U128)
  combined (enabled : Bool) : Call Unit
  nested (enabled : Bool) : Call Unit
  either (enabled : Bool) : Call Bool
  chain (enabled : Bool) : Call Bool
  guarded (enabled : Bool) : Call Unit
  explicitGuard (enabled : Bool) : Call Unit
  snapshot : View (U256 × U256 × U256)
  deriving Interface

def advance : Action [] U256 := do
  Book.store.cursor += 1
  Book.store.cursor.load

def replaceAmount : Action [] U256 := do
  Book.store.amounts[1] ≔ 100
  advance

def impl : API.Impl where
  inlineKey := do
    Book.store.amounts[← advance] += 1
  namedKey := do
    let key ← advance
    Book.store.amounts[key] += 1
  subtract := do
    Book.store.amounts[1] ≔ 7
    Book.store.amounts[2] ≔ 9
    Book.store.amounts[← advance] -= 1
  overwrite := do
    Book.store.amounts[1] ≔ 7
    Book.store.amounts[← advance] += (← replaceAmount)
  packed := do
    Book.store.scratch[1].high ≔ 9
    Book.store.scratch[← advance].low += 3
    return (← Book.store.scratch[1].low.load, ← Book.store.scratch[1].high.load)
  combined enabled := do
    if enabled && (← advance) == 1 then
      Book.store.amounts[1] ≔ 7
  nested enabled := do
    if enabled then
      if (← advance) == 1 then
        Book.store.amounts[1] ≔ 7
  either enabled := do
    let ok ← (do return enabled || (← advance) == 1)
    return ok
  chain enabled := do
    return enabled && (← advance) == 1 && ((← advance) == 2 || (← advance) == 3)
  guarded enabled := do
    require enabled else Error.revert (.TooHigh (← advance))
  explicitGuard enabled := do
    if !enabled then
      let n ← advance
      Error.revert (.TooHigh n)
  snapshot := do
    return (← Book.store.cursor.load, ← Book.store.amounts[1].load, ← Book.store.amounts[2].load)

def contract : Contract := impl.module.deployed "ActionOrder"

/-- A disabled update leaves every starting state unchanged. -/
theorem disabled (c : Context) (s : State) :
    (contract.handler API.combined.sig).run false c s = .ok ((), s) := by
  rfl

/-- A true left operand suffices in any state, including an exhausted cursor. -/
theorem sufficient (c : Context) (s : State) :
    (contract.handler API.either.sig).run true c s = .ok (true, s) := by
  rfl

/-- Passing a guard leaves the state untouched even when building its error writes storage. -/
theorem accepted (c : Context) (s : State) :
    (contract.handler API.guarded.sig).run true c s = .ok ((), s) := by
  rfl

-- A host block keeps Lean's sequencing even with contract notation in scope.
def host : StateM Nat Bool := do
  return true || (← do modify (· + 1); pure false)

#guard Id.run (host.run 0) == (true, 1)

private def observe (d : Deployed) (sig : Sig) (args : Values sig.params)
    (expected : Ended) (cells : List U256) : Except String Unit := do
  let data := calldata sig.name sig.params (Values.encode sig.params args)
  let (post, outcome) ← call d 0x1111 data
  expect sig.name outcome expected
  let getter := API.snapshot.sig
  let (_, snapshot) ← call post 0x1111 (calldata getter.name getter.params [])
  expect s!"{sig.name} storage" snapshot (.returned (wordBytes cells))

def sequencing : Test :=
  { name := "order: single updates and conditional effects"
    check := do
      let d ← deploy contract 0x1111 0x2222
      let done := Ended.returned .empty
      let yes := Ended.returned (wordBytes [1])
      let no := Ended.returned (wordBytes [0])
      let failed := Ended.reverted (Failure.error Error.TooHigh.decl [1]).data
      observe d API.inlineKey.sig () done [1, 1, 0]
      observe d API.namedKey.sig () done [1, 1, 0]
      observe d API.subtract.sig () done [1, 6, 9]
      -- Read 7 before the right operand writes 100 and returns 2.
      observe d API.overwrite.sig () done [2, 9, 0]
      observe d API.packed.sig () (.returned (wordBytes [3, 9])) [1, 0, 0]
      observe d API.combined.sig (false, ()) done [0, 0, 0]
      observe d API.combined.sig (true, ()) done [1, 7, 0]
      observe d API.nested.sig (false, ()) done [0, 0, 0]
      observe d API.nested.sig (true, ()) done [1, 7, 0]
      observe d API.either.sig (true, ()) yes [0, 0, 0]
      observe d API.either.sig (false, ()) yes [1, 0, 0]
      observe d API.chain.sig (false, ()) no [0, 0, 0]
      observe d API.chain.sig (true, ()) yes [2, 0, 0]
      observe d API.guarded.sig (true, ()) done [0, 0, 0]
      observe d API.guarded.sig (false, ()) failed [0, 0, 0]
      observe d API.explicitGuard.sig (true, ()) done [0, 0, 0]
      observe d API.explicitGuard.sig (false, ()) failed [0, 0, 0] }

end Tests.Order.Actions
