import Tests.Recursive
import Omegyu.Dsl.Packing

/-!
# Arrays of labelled positions in recursive values

Each entry can have zero, one or many children. A fold and a lazy
lookup see the same order and the same group boundaries.
-/

namespace Tests.Recursive.Repeated

open Omegyu Omegyu.Dsl Omegyu.Check

structure Edge (α : Type) where
  bonus : U32
  child : α

inductive Step (α : Type) where
  | skip
  | edge (item : Edge α)
  | group (xs : List α)

inductive Tree (α : Type) where
  | leaf (x : α)
  | branch (xs : Array (Step (Tree α)))
  deriving Storable

example : (Tree.nodeFormat (α := U64)).representation.access.storage =
    .prod (.value .u256) (.prod (.value .unit) (.prod (.list (.value .u256)) (.value .unit))) := rfl

example : (Std.Packing.representation (.array (.array (.tuple [.u64, .u64])))).access.storage =
    .list (.list (.value .u256)) := rfl

example : (Std.Packing.representation
    (.vector (.array (.tuple [.u64, .u64])) 2 (by decide))).access.storage =
    .prod (.list (.value .u256)) (.prod (.list (.value .u256)) (.value .unit)) := rfl

inductive Deep (α : Type) where
  | leaf (x : α)
  | group (xs : List (Array (List (Array (Deep α)))))
  deriving Storable

example : (Deep.nodeFormat (α := U64)).representation.access.storage =
    .prod (.value .u256) (.prod (.value .unit)
      (.prod (.list (.list (.list (.value .u256)))) (.value .unit))) := rfl

example : Action.On (Deep U64) [U64] Unit := fun tree x =>
  tree.build (.group [#[[#[.leaf x], #[]]], #[]])

structure State where
  tree : AtSlot 8 (Tree U64)
  scratch : AtSlot 8 (Tree U64) .transient
  deriving Storage

def total : Action.On (Tree U64) [] U64 := fun tree =>
  tree.fold {
    leaf := pure
    branch := fun xs => xs.fold 0 fun e acc => e.cases {
      skip := pure acc
      edge := fun item => item.cases { mk := fun bonus x => pure (acc + bonus.resize + x) }
      group := fun ys => ys.fold acc fun x n => pure (n + x) } }

def makeTree : Action [U64] Unit := fun x =>
  State.store.scratch.build (.branch #[.edge (.mk 3 (.leaf x)), .skip,
    .group [.leaf 5, .leaf 4], .group []])

def count : Action [U256] U256 := fun i =>
  State.store.tree.cases {
    leaf := fun _ => pure 0
    branch := fun xs => do
      let item ← xs.at i
      item.cases { skip := pure 0, edge := fun _ => pure 1, group := fun ys => pure ys.length } }

def contract : Contract := (Module.ofMethods [
  .procedure "store" [Tree U64] fun tree => State.store.tree.set tree,
  .procedure "makeTree" [U64] makeTree,
  .view "total" [] U64 (total State.store.tree),
  .view "scratch" [] U64 (total State.store.scratch),
  .view "count" [U256] U256 count,
  .view "ignore" [Tree U64] U64 fun t =>
    Tree.Expr.fold (α := U64) t { leaf := pure, branch := fun _ => pure 0 }
]).deployed "Labelled"

def sample (x : U64) : Tree U64 :=
  .branch #[.edge ⟨3, .leaf x⟩, .skip, .group [.leaf 5, .leaf 4], .group []]

def input (name : String) (nodes : (Ty.of (Tree U64)).denote) : ByteArray :=
  calldata name [Tree U64] (Values.encode [Tree U64] (nodes, ()))

def invalid : List (List (Tree.Node U64)) :=
  [[.leaf 3, .branch [.skip, .edge (.mk 42 1)]],
   [.leaf 3, .branch [.edge (.mk 42 0), .group (0, 2)]],
   [.leaf 3, .branch [.group (1, 0), .skip]]]

def scenario : Test :=
  { name := "recursive: arrays of choices containing labelled, grouped or absent children"
    check := do
      let d ← deploy contract 1 106
      let (d, stored) ← call d 1 (input "store" (toVal (sample 7)))
      expect "stored" stored (.returned default)
      let (d, built) ← call d 1 (calldata "makeTree" [.u64] [2])
      expect "built" built (.returned default)
      expect "persistent length" (d.world.sload d.address 8) 4
      expect "transient length" (d.world.transient.getD (d.address, 8) 0) 4
      let data := U256.ofBytes (Keccak.hash (wordBytes [8]))
      let labels := U256.ofBytes (Keccak.hash (wordBytes [data + 7]))
      let high : U256 := 3 <<< 66
      expect "array length" (d.world.sload d.address (data + 7)) 4
      for (x, i) in ([13, 0, high + 6, high + 14, 0] : List U256).zipIdx do
        let slot := labels + BitVec.ofNat 256 i
        expect "packed label" (d.world.sload d.address slot) x
        expect "packed temporary label" (d.world.transient.getD (d.address, slot) 0) x
      for (n, i) in ([1, 0, 2, 0] : List U256).zipIdx do
        let (_, result) ← call d 1 (calldata "count" [.u256] [BitVec.ofNat 256 i])
        expect "selected item" result (.returned (wordBytes [n]))
      let (_, out) ← call d 1 (calldata "count" [.u256] [4])
      expect "end of sequence" out (.reverted (Failure.panic 0x32).data)
      for bad in invalid do
        unless (Tree.decode? bad).isNone do throw "accepted invalid label"
        for name in ["store", "ignore"] do
          let (_, failed) ← call d 1 (input name (toVal bad))
          expect "bad child in sequence" failed (.reverted (Failure.panic invalidTag).data)
      for (name, n) in [("total", 19), ("scratch", 14)] do
        let (_, result) ← call d 1 (calldata name [] [])
        expect name result (.returned (wordBytes [n])) }

end Tests.Recursive.Repeated
