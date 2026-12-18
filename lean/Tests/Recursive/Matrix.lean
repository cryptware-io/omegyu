import Tests.Recursive
import Omegyu.Dsl.Packing

/-!
# Packed arrays in a copied tree

The tree has two ragged collections in one branch. A copied array of
narrow integers and a series of labelled edges need the same layout
at the inner boundary, with a different stride for each element type.
-/

namespace Tests.Recursive.Matrix

open Omegyu Omegyu.Dsl Omegyu.Check

structure Edge (α : Type) where
  weight : U32
  child : α

inductive Tree where
  | leaf (x : U64)
  | branch (values : Array (Array U64)) (groups : List (Array (Edge Tree)))
  deriving Storable

structure State where
  tree : AtSlot 4 Tree
  scratch : AtSlot 4 Tree .transient
  deriving Storage

def sample (x : U64) : Tree :=
  .branch #[#[1, 2, 3, 4, x], #[], #[5]]
    [#[⟨7, .leaf 2⟩, ⟨8, .leaf 3⟩, ⟨9, .leaf 4⟩], #[]]

def make : Action [Tree] Unit := fun x => State.store.scratch.set x

def total : Action.On Tree [] U64 := fun tree =>
  tree.fold {
    leaf := pure
    branch := fun values groups => do
      let row ← val (.bin .item values (.const 0))
      let start ← val (.bin .item row (.const 4))
      groups.fold start fun group acc => group.fold acc fun item a =>
        item.cases { mk := fun w child => pure (a + w.resize + child) } }

set_option maxHeartbeats 1200000 in
def contract : Contract := (Module.ofMethods [
  .procedure "store" [Tree] fun x => State.store.tree.set x,
  .procedure "make" [Tree] make,
  .view "sum" [] U64 (total State.store.tree),
  .view "scratch" [] U64 (total State.store.scratch)
]).deployed "Matrix"

def input (name : String) (x : U64) : ByteArray :=
  calldata name [Tree] (Values.encode [Tree] (toVal (sample x), ()))

private def data (i : U256) : U256 := U256.ofBytes (Keccak.hash (wordBytes [i]))

def scenario : Test :=
  { name := "recursive: word sharing inside arrays of rows and labelled children"
    check := do
      let d ← deploy contract 1 112
      let (d, stored) ← call d 1 (input "store" 6)
      expect "stored" stored (.returned default)
      let (d, built) ← call d 1 (input "make" 7)
      expect "temporary" built (.returned default)
      let root := data 4 + 9
      let rows := data (root + 1)
      let groups := data (root + 2)
      let first : U256 := 1 ||| (2 <<< 64) ||| (3 <<< 128) ||| (4 <<< 192)
      let edges : U256 := 7 ||| ((8 ||| (1 <<< 32)) <<< 96)
      let locations : List (U256 × U256) :=
        [(4, 4), (root + 1, 3), (root + 2, 2), (rows, 5), (rows + 1, 0), (rows + 2, 1),
         (data rows, first), (data rows + 2, 0), (data (rows + 2), 5),
         (groups, 3), (groups + 1, 0), (data groups, edges),
         (data groups + 1, 9 ||| (2 <<< 32)), (data groups + 2, 0)]
      for (slot, w) in locations do
        expect "persistent word" (d.world.sload d.address slot) w
        expect "temporary word" (d.world.transient.getD (d.address, slot) 0) w
      expect "partial word" (d.world.sload d.address (data rows + 1)) 6
      expect "temporary partial" (d.world.transient.getD (d.address, data rows + 1) 0) 7
      for (name, result) in [("sum", 39), ("scratch", 40)] do
        let (_, actual) ← call d 1 (calldata name [] [])
        expect name actual (.returned (wordBytes [result])) }

end Tests.Recursive.Matrix
