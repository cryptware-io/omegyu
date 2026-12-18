import Tests.Recursive
import Omegyu.Dsl.Packing

/-!
# Products and sums around recursive positions

A group has metadata, one child and any number of additional children.
The enclosing choice can carry a different payload or no children at all.
Neither wrapper needs its own arena.
-/

namespace Tests.Recursive.Layers

open Omegyu Omegyu.Dsl Omegyu.Check

structure Group (α : Type) where
  bonus : U32
  first : α
  others : List α
  deriving Storable

inductive Choice (α : Type) where
  | add (fee : U64) (arg : α)
  | group (items : Group α)
  | skip

inductive Nested (α : Type) where
  | leaf (x : α)
  | branch (w : Choice (Nested α))
  deriving Storable

example : (Nested.nodeFormat (α := U64)).stop 0 = 227 := rfl
example : Shape.of (Nested U64) = .list (.value .u256) := rfl
example : (Nested.nodeFormat (α := U256)).storage.size = 2 := rfl

/-- There is no direct base constructor. The inner option supplies one. -/
inductive Wrapped where
  | entry (opt : Option (Wrapped × Array Wrapped))
  deriving Value

example : (ofVal (Ty.of Wrapped).zero : Wrapped) = .entry none := rfl

-- The same choice type is shared. No Cartesian product of alternatives.
inductive Many where
  | done
  | branch (a b c d e f g h i j k l : Choice Many)
  deriving Storable

example : Many.nodeFormat.storage.size = 12 := by decide +kernel

structure ByAddress (α : Type) where
  next : α
  balances : Address → U256
  deriving Storable

inductive Indexed where
  | empty
  | entry (row : ByAddress Indexed)

/--
error: deriving Value: the field `balances` of `Tests.Recursive.Layers.ByAddress.mk` is a mapping.
  A recursive node needs a value that can be copied
-/
#guard_msgs (whitespace := lax) in
deriving instance Storable for Indexed

structure State where
  tree : AtSlot 5 (Nested U64)
  scratch : AtSlot 5 (Nested U64) .transient
  deriving Storage

def total : Action.On (Nested U64) [] U64 := fun tree =>
  tree.fold {
    leaf := pure
    branch := fun w => w.cases {
      skip := pure 0
      add := fun fee x => pure (fee + x)
      group := fun p => p.cases {
        mk := fun bonus x xs => xs.fold (x + bonus.resize) fun y n => pure (n + y) } } }

def makeTree : Action [U64] Unit := fun x =>
  State.store.scratch.build (.branch (.group (.mk 42 (.leaf x)
    [.branch (.add 4 (.leaf 7)), .leaf 5])))

def contract : Contract := (Module.ofMethods [
  .procedure "store" [Nested U64] fun tree => State.store.tree.set tree,
  .procedure "makeTree" [U64] makeTree,
  .view "total" [] U64 (total State.store.tree),
  .view "scratch" [] U64 (total State.store.scratch),
  .view "ignore" [Nested U64] U64 fun t =>
    Nested.Expr.fold (α := U64) t { leaf := pure, branch := fun _ => pure 0 }
]).deployed "NestedTree"

def sample (x : U64) : Nested U64 :=
  .branch (.group ⟨42, .leaf x, [.branch (.add 4 (.leaf 7)), .leaf 5]⟩)

def input (name : String) (nodes : (Ty.of (Nested U64)).denote) : ByteArray :=
  calldata name [Nested U64] (Values.encode [Nested U64] (nodes, ()))

def invalid : List (List (Nested.Node U64)) :=
  [[.leaf 3, .branch (.add 1 1)],
   [.leaf 3, .branch (.group (.mk 42 1 (0, 1)))],
   [.leaf 3, .branch (.group (.mk 42 0 (0, 2)))],
   [.leaf 3, .branch (.group (.mk 42 0 (1, 0)))]]

def scenario : Test :=
  { name := "recursive: sums of products, nested bounds, shared arena and both regions"
    check := do
      let d ← deploy contract 1 105
      let (d, stored) ← call d 1 (input "store" (toVal (sample 2)))
      expect "stored" stored (.returned default)
      let (d, built) ← call d 1 (calldata "makeTree" [.u64] [3])
      expect "built" built (.returned default)
      let base := U256.ofBytes (Keccak.hash (wordBytes [5]))
      expect "persistent length" (d.world.sload d.address 5) 5
      expect "transient length" (d.world.transient.getD (d.address, 5) 0) 5
      let group : U256 := 3 ||| (42 <<< 3) ||| (1 <<< 35) ||| (2 <<< 99) ||| (4 <<< 163)
      for (v, i) in ([14, 4, 33, 10, group] : List U256).zipIdx do
        let slot := base + BitVec.ofNat 256 i
        expect "stored node" (d.world.sload d.address slot) v
        expect "built node" (d.world.transient.getD (d.address, slot) 0) (if i == 1 then 6 else v)
      for bad in invalid do
        unless (Nested.decode? bad).isNone do throw "accepted invalid nested reference"
        for name in ["store", "ignore"] do
          let (_, failed) ← call d 1 (input name (toVal bad))
          expect "nested prefix" failed (.reverted (Failure.panic invalidTag).data)
      for (name, n) in [("total", 60), ("scratch", 61)] do
        let (_, result) ← call d 1 (calldata name [] [])
        expect name result (.returned (wordBytes [n])) }

end Tests.Recursive.Layers
