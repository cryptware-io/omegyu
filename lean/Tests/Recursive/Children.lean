import Tests.Recursive
import Omegyu.Dsl.Packing

/-!
# Variable arity and mixed recursive positions

Check a parameterized constructor with any number of children. Compare a
host value, a DSL builder, memory folds and both storage regions, including
the words for an empty group and an unbalanced branch.
-/

namespace Tests.Recursive.Children

open Omegyu Omegyu.Dsl Omegyu.Check

inductive Rose (α : Type) where
  | leaf (x : α)
  | branch (children : List (Rose α))
  deriving Value

inductive Mixed (α : Type) where
  | row (value : α) (children : Array (Mixed α))
  | fork (left : Mixed α) (middle : List (Mixed α)) (right : Mixed α)
  deriving Storable

example : Shape.of (Rose U64) = .list (.value .u256) := rfl
example : (Rose.nodeFormat (α := U64)).stop 0 = 129 := rfl
example : (Rose.nodeFormat (α := U256)).storage.size = 2 := rfl
example : (Mixed.nodeFormat (α := U64)).storage.size = 2 := rfl

theorem roundtrip (t : Rose U64) (bound : (t.emitNodes #[]).size ≤ 2 ^ 256) :
    (ofVal (toVal t) : Rose U64) = t := by
  have node (x : Rose.Node U64) : (ofVal (toVal x) : Rose.Node U64) = x := by cases x <;> rfl
  change (Rose.decode? (((t.emitNodes #[]).toList.map toVal).map ofVal)).getD _ = t
  rw [List.map_map, show (ofVal ∘ toVal : Rose.Node U64 → Rose.Node U64) = id from funext node,
    List.map_id, Rose.decode_emit t bound]
  rfl

structure Forest where
  tree : AtSlot 7 (Rose U64)
  scratch : AtSlot 7 (Rose U64) .transient
  deriving Storage

-- Preserve record projections through the fold's inputs, children, result,
-- and accumulator. The same algebra runs on calldata and both storage areas.
structure Totals where
  amount : U64
  deriving Value

def amounts : Rose.Fold U64 Totals [Totals] := fun start => {
  leaf x := pure (.mk x)
  branch xs := xs.fold start fun x acc => pure (.mk (x.amount + acc.amount)) }

example : Action [Rose U64, Totals] U64 := fun tree start => do
  let a ← tree.fold (amounts start)
  let b ← Forest.store.tree.fold (amounts a)
  let c ← Forest.store.scratch.fold (amounts b)
  let last ← tree.walk c fun acc _ => pure (acc.withAmount (acc.amount + 1))
  return last.amount

def total : Action.On (Rose U64) [] U64 := fun tree =>
  tree.fold { leaf := pure, branch := fun xs => xs.fold 0 fun x n => pure (n + x) }

def makeTree : Action [U64, U64, U64] Unit := fun x y z => do
  Forest.store.scratch.build (.branch [.leaf x, .branch [.leaf y, .leaf z], .branch []])

def childCount : Action [U256] U256 := fun i =>
  Forest.store.tree.cases {
    leaf := fun _ => pure 0
    branch := fun xs => do
      let child ← xs.at i
      child.cases { leaf := fun _ => pure 0, branch := fun ys => pure ys.length } }

set_option maxHeartbeats 800000 in
def contract : Contract := (Module.ofMethods [
  .procedure "store" [Rose U64] fun tree => Forest.store.tree.set tree,
  .procedure "makeTree" [U64, U64, U64] makeTree,
  .view "count" [U256] U256 childCount,
  .view "total" [] U64 (total Forest.store.tree),
  .view "scratch" [] U64 (total Forest.store.scratch),
  .view "fromInput" [Rose U64] U64 fun t =>
    Rose.Expr.fold (α := U64) t
      { leaf := pure, branch := fun xs => xs.fold 0 fun x n => pure (n + x) }
]).deployed "Forest"

def sample : Rose U64 := .branch [.leaf 7, .branch [.leaf 5, .leaf 9], .branch []]

def input (name : String) (nodes : (Ty.of (Rose U64)).denote) : ByteArray :=
  calldata name [Rose U64] (Values.encode [Rose U64] (nodes, ()))

def scenario : Test :=
  { name := "recursive: variable arity, checked sibling intervals, both regions and two leaf widths"
    check := do
      let d ← deploy contract 1 104
      let (_, memory) ← call d 1 (input "fromInput" (toVal sample))
      expect "memory fold" memory (.returned (wordBytes [21]))
      let (d, stored) ← call d 1 (input "store" (toVal sample))
      expect "stored" stored (.returned default)
      let (d, built) ← call d 1 (calldata "makeTree" [.u64, .u64, .u64] [8, 1, 4])
      expect "built" built (.returned default)
      let base := U256.ofBytes (Keccak.hash (wordBytes [7]))
      expect "persistent arena length" (d.world.sload d.address 7) 6
      expect "transient arena length" (d.world.transient.getD (d.address, 7) 0) 6
      let group := fun (lo hi : U256) => 1 ||| (lo <<< 1) ||| (hi <<< 65)
      let links := [group 0 2, group 2 2, group 2 5]
      for (v, i) in ([10, 18, 14] ++ links).zipIdx do
        expect "stored node" (d.world.sload d.address (base + BitVec.ofNat 256 i)) v
      for (v, i) in ([2, 8, 16] ++ links).zipIdx do
        expect "built node" (d.world.transient.getD (d.address, base + BitVec.ofNat 256 i) 0) v
      for (n, i) in ([0, 2, 0] : List U256).zipIdx do
        let (_, result) ← call d 1 (calldata "count" [.u256] [BitVec.ofNat 256 i])
        expect "selected group" result (.returned (wordBytes [n]))
      let (_, out) ← call d 1 (calldata "count" [.u256] [3])
      expect "end of group" out (.reverted (Failure.panic 0x32).data)
      for bounds in ([(1, 0), (0, 2), (2, 2)] : List (U256 × U256)) do
        let bad : List (Rose.Node U64) := [.leaf 3, .branch bounds]
        unless (Rose.decode? bad).isNone do throw "accepted malformed child interval"
        for name in ["store", "fromInput"] do
          let (_, failed) ← call d 1 (input name (toVal bad))
          expect "reversed or out-of-prefix interval" failed (.reverted (Failure.panic invalidTag).data)
      for (name, n) in [("total", 21), ("scratch", 13)] do
        let (_, result) ← call d 1 (calldata name [] [])
        expect name result (.returned (wordBytes [n])) }

end Tests.Recursive.Children
