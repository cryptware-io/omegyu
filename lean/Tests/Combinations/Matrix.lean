import Tests.Combinations.Calls

/-! # Combine different implementations of the same byte count in both orders -/

namespace Tests.Combinations.Matrix

open Omegyu Omegyu.Dsl Omegyu.Check
open Calls (IQuery service)

/-- Each operation measures one input. Vary the intermediate types and control
flow while keeping the same specification for every two-operation program. -/
inductive Measure where
  | localSize | typed | copy | rawSize | branch | loop
  deriving Repr

def measure (how : Measure) : Action [Address, Bytes] U256 := fun target data => do
  let peer := IQuery.Handle.mk target
  match how with
  | .localSize => return data.length
  | .typed => peer.size data
  | .copy => return (← peer.copy data).length
  | .rawSize =>
    let (ok, result) ← staticCall target (ABI.calldata IQuery.size.sig data)
    requireElse (ok && result.length == 32) (panicWith 0x01)
    return result.chunk 0
  | .branch =>
    if data.length ≤ 32 then return ← peer.size data
    return (← peer.copy data).length
  | .loop =>
    forRange data.length 0 fun _ count => pure (count + 1)

structure State where
  last : AtSlot 3 U256
  deriving Storage

structure IPair where
  run (peer : Address) (x y : Bytes) (seed : U256) : Call U256
  deriving Interface

def impl (a b : Measure) : IPair.Impl where
  run peer x y seed := do
    let left ← measure a peer x
    State.store.last ≔ seed * 2 + left
    let right ← measure b peer y
    let result ← (← State.store.last.load) * 2 + right
    State.store.last ≔ result
    return result

-- Each contract fixes both operations before the layout and uniformity checks.
set_option maxHeartbeats 4000000 in
def contract (a b : Measure) : Contract :=
  (impl a b).module.deployed "Pair"
    (layout := by cases a <;> cases b <;> exact .use State.layout)
    (uniform := by cases a <;> cases b <;> uniform_proof)

def check (base : Net) (share : Bool) (a b : Measure) : Except String Unit := do
  let net ← base.deploy (contract a b) alice 162 () (share := share)
  for (x, y) in [(0, 0), (31, 33), (65, 32)] do
    let args := fun seed => (161, payload x, payload y, seed, ())
    let answer := BitVec.ofNat 256 (4 * 11 + 2 * x + y)
    let live ← step net 162 IPair.run.sig (args 11) (words [answer])
    expect "final state" (live.world.sload 162 3) answer
    -- The first update fits. Doubling it after the second operation overflows.
    let failed ← step live 162 IPair.run.sig (args (1 <<< 254)) (panic 0x11)
    expect "state after overflow" (failed.world.sload 162 3) answer

def pairs : Test := both "all ordered pairs of byte-counting operations" fun share => do
  let base ← Net.new.deploy service alice 161 () (share := share)
  let choices : List Measure := [.localSize, .typed, .copy, .rawSize, .branch, .loop]
  for a in choices do
    for b in choices do
      (check base share a b).mapError fun reason => s!"{repr a} then {repr b}: {reason}"

def tests : List Test := [pairs]

end Tests.Combinations.Matrix
