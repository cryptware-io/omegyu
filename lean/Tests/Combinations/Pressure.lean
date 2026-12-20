import Tests.Combinations.Calls

/-! # Keep a complete fixed array live across a loop, a branch and a static call -/

namespace Tests.Combinations.Pressure

open Omegyu Omegyu.Dsl Omegyu.Check
open Calls (IQuery service)

/-- Each iteration uses a dynamic index. The last element selected must
survive both the child call and the jump to the next iteration. -/
def sweep (n : Nat) (positive : 0 < n) : Method .unit :=
  let row := Ty.vector .u256 n positive
  .view "sweep" [row, Address, Bytes, U256] row fun xs peer data rounds =>
    forRange rounds xs fun i acc => do
      let index := i % (BitVec.ofNat 256 n)
      let old ← acc[index]
      let delta ← if i % 2 == 0 then (IQuery.Handle.mk peer).size data else pure i
      return acc.update index (old + delta)

def contract (n : Nat) (positive : 0 < n) : Contract :=
  (Module.ofMethods [sweep n positive]).deployed "Sweep"

def check (base : Net) (share : Bool) (n : Nat) (positive : 0 < n) : Except String Unit := do
  let net ← base.deploy (contract n positive) alice 142 () (share := share)
  let xs := (List.range n).map (fun i => BitVec.ofNat 256 (i * 7 + 5))
  let input : {xs : List U256 // xs.length = n} := ⟨xs, by simp [xs]⟩
  for rounds in [0, 1, n + 2] do
    let output := (List.range n).map fun j =>
      let visits := (List.range rounds).filter fun i => i % n == j
      let change := (visits.map fun i => if i % 2 == 0 then 33 else i).sum
      BitVec.ofNat 256 (j * 7 + 5 + change)
    let _ ← step net 142 (sweep n positive).sig
      (input, 141, payload 33, BitVec.ofNat 256 rounds, ()) (words output)

def pressure : Test := both "loop-carried vectors on both sides of the DUP limit" fun share => do
  let base ← Net.new.deploy service alice 141 () (share := share)
  for n in [1, 2, 7, 13, 14, 15, 16, 17, 18, 24, 32] do
    if pos : n > 0 then
      (check base share n pos).mapError fun reason => s!"width={n}: {reason}"

def tests : List Test := [pressure]

end Tests.Combinations.Pressure
