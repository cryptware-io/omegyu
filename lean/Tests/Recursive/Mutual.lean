import Tests.Recursive
import Omegyu.Dsl.Packing

/-!
# One arena for a family of recursive sorts

A term has no base constructor. Its shortest finite value needs a
forest. A forest can contain a whole interval of terms and another
forest. Each edge needs both the right position and the right sort.
-/

namespace Tests.Recursive.Mutual

open Omegyu Omegyu.Dsl Omegyu.Check

mutual
  inductive Term (α : Type) where
    | wrap (entries : Forest α)

  inductive Forest (α : Type) where
    | leaf (x : α)
    | more (terms : List (Term α)) (rest : Forest α)
end

deriving instance Storable for Term, Forest

example : (Term.nodeFormat (α := U64)).stop 0 = 194 := rfl
example : Shape.of (Term U64) = .list (.value .u256) := rfl
example : Shape.of (Forest U64) = .list (.value .u256) := rfl
example : (ofVal (Ty.of (Term U64)).zero : Term U64) = .wrap (.leaf 0) := rfl

/-- Repeated instantiations of one cyclic container need distinct sorts,
even when both use the very same constructor declarations. -/
inductive Grove where
  | split (left : Chain Grove) (right : Chain (Option Grove))
  deriving Storable

example {V : Ty → Type} : Grove.Build V :=
  .split (.link (.split .nil .nil) .nil) (.link .none .nil)

structure State where
  term : AtSlot 9 (Term U64)
  forest : AtSlot 9 (Forest U64) .transient
  deriving Storage

def total : Term.Fold U64 U64 where
  wrap := pure
  leaf := pure
  more := fun terms rest => terms.fold rest fun x acc => pure (acc + x)

def make : Action [U64] Unit := fun x =>
  State.store.forest.build (.more [.wrap (.leaf 4), .wrap (.leaf x)] (.leaf 5))

set_option maxHeartbeats 800000 in
def contract : Contract := (Module.ofMethods [
  .procedure "store" [Term U64] fun tree => State.store.term.set tree,
  .procedure "make" [U64] make,
  .view "sum" [] U64 (State.store.term.fold total),
  .view "scratch" [] U64 (State.store.forest.fold total),
  .view "input" [Term U64] U64 fun t => Term.Expr.fold (α := U64) t total,
  .view "ignore" [Term U64] U64 fun t =>
    Term.Expr.fold (α := U64) t { wrap := pure, leaf := pure, more := fun _ _ => pure 0 }
]).deployed "Mutual"

def sample (n : U64) : Term U64 :=
  .wrap (.more [.wrap (.leaf 4), .wrap (.leaf n)] (.leaf 5))

def input (name : String) (nodes : (Ty.of (Term U64)).denote) : ByteArray :=
  calldata name [Term U64] (Values.encode [Term U64] (nodes, ()))

def malformed : List (List (Term.Node U64)) :=
  [[.leaf 7],
   [.leaf 7, .wrap 0, .wrap 1],
   [.leaf 7, .wrap 0, .more (0, 2) 0, .wrap 2],
   [.leaf 7, .wrap 0, .more (1, 2) 1, .wrap 2],
   [.leaf 7, .wrap 0, .more (1, 3) 0, .wrap 2]]

def scenario : Test :=
  { name := "recursive: mutual sorts, checked groups, wrong roots and rollback"
    check := do
      let d ← deploy contract 1 109
      let (d, stored) ← call d 1 (input "store" (toVal (sample 6)))
      expect "stored" stored (.returned default)
      let (_, memory) ← call d 1 (input "input" (toVal (sample 7)))
      expect "memory" memory (.returned (wordBytes [16]))
      let (d, made) ← call d 1 (calldata "make" [.u64] [8])
      expect "built" made (.returned default)
      let base := U256.ofBytes (Keccak.hash (wordBytes [9]))
      let group : U256 := 2 ||| (2 <<< 2) ||| (4 <<< 66) ||| (4 <<< 130)
      expect "persistent length" (d.world.sload d.address 9) 7
      expect "transient length" (d.world.transient.getD (d.address, 9) 0) 6
      for (v, i) in ([17, 25, 0, 4, 21, group, 20] : List U256).zipIdx do
        let slot := base + BitVec.ofNat 256 i
        expect "stored node" (d.world.sload d.address slot) v
        if i < 6 then
          expect "built node" (d.world.transient.getD (d.address, slot) 0) (if i == 1 then 33 else v)
      let mut after := d
      for bad in malformed do
        unless (Term.decode? bad).isNone do throw "wrong sort accepted by decoder"
        for name in ["store", "ignore"] do
          let (next, failed) ← call after 1 (input name (toVal bad))
          expect "wrong sort or future child" failed (.reverted (Failure.panic invalidTag).data)
          after := next
      for (name, n) in [("sum", 15), ("scratch", 17)] do
        let (_, result) ← call after 1 (calldata name [] [])
        expect name result (.returned (wordBytes [n])) }

end Tests.Recursive.Mutual
