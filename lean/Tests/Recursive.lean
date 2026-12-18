import Omegyu.Check
import Omegyu.Compile.Abi
import Omegyu.Dsl.Notation
import Tests.Unit

/-!
# A binary tree in a contract

Child references are internal. The contract author gets the leaf value
or both subtrees from a case split, and both results from a fold.
-/

namespace Tests.Recursive

open Omegyu Omegyu.Dsl Omegyu.Check

inductive Tree where
  | leaf (amount : U128)
  | branch (left right : Tree)
  deriving Value, DecidableEq, Repr

inductive Chain (α : Type) where
  | nil
  | link (head : α) (tail : Chain α)
  deriving Value, DecidableEq

inductive Wide where
  | leaf (n : U256)
  | branch (left right : Wide)
  deriving Value, Storable

inductive TextTree where
  | tip (text : String)
  | fork (l r : TextTree)
  deriving Value

example : Shape.of Tree = .list (.value .u256) := rfl
example : Shape.of Wide = .list (.value (.tuple [.u256, .u256])) := rfl
example : Shape.of (Chain U128) = .list (.value .u256) := rfl
example : TextTree.nodeFormat.storage.size = 2 := rfl

/-- A common power-of-two bound on both children can use one comparison.
Combining two values below three would wrongly reject one and two. -/
example : Ir.Expr.step2 .and (.bin .lt (.var 0) (.lit 256)) (.bin .lt (.var 1) (.lit 256)) =
    .bin .lt (.bin .or (.var 0) (.var 1)) (.lit 256) := rfl

example : Ir.Expr.step2 .and (.bin .lt (.var 0) (.lit 3)) (.bin .lt (.var 1) (.lit 3)) =
    .bin .and (.bin .lt (.var 0) (.lit 3)) (.bin .lt (.var 1) (.lit 3)) := rfl

example : Ir.Facts.ranged [(.bin .lt (.bin .or (.var 0) (.var 1)) (.lit 256), .lit 1)]
    (.bin .and (.var 1) (.lit 0x10ff)) = .var 1 := rfl

example : Ir.Facts.keeps 255 0x10fe = false := rfl

structure State where
  tree : Tree
  deriving Storable

def state : StoreOf State := Store.root _

def scratch : StoreOf (U256 → Tree) := Store.named "example.temporary" .transient

def echo : Action [Tree] U128 := fun x => do
  scratch[7].set x
  scratch[7].fold { leaf := pure, branch := fun a b => pure (a + b) }

def pair : Action [U128, U128] Unit := fun x y =>
  state.tree.build (.branch (.leaf x) (.leaf y))

def replace : Action [Tree] Unit := fun tree => state.tree.set tree

def total : Action [] U128 :=
  state.tree.fold { leaf := pure, branch := fun a b => pure (a + b) }

def left : Action [] U128 :=
  state.tree.cases {
    leaf := pure
    branch := fun child _ => child.cases { leaf := pure, branch := fun _ _ => pure 0 } }

def leaves : Action [] U256 :=
  state.tree.walk 0 fun n node =>
    node.cases { leaf := fun _ => pure (n + 1), branch := fun _ _ => pure n }

def sumInput : Action [Tree] U128 := fun tree =>
  Tree.Expr.fold tree { leaf := pure, branch := fun a b => pure (a + b) }

def contract : Contract :=
  (Module.ofMethods [
    .procedure "replace" [Tree] replace,
    .returning "echo" [Tree] .u128 echo,
    .procedure "pair" [U128, U128] pair,
    .view "total" [] .u128 total,
    .view "left" [] .u128 left,
    .view "leaves" [] .u256 leaves,
    .view "sumInput" [Tree] .u128 sumInput
  ]).deployed "Tree"

def sample : Tree := .branch (.leaf 7) (.branch (.leaf 5) (.leaf 9))

def input (name : String) (nodes : (Ty.of Tree).denote) : ByteArray :=
  calldata name [Tree] (Values.encode [Tree] (nodes, ()))

def scenario : Test :=
  { name := "recursive: structural fold, one path, streaming count and malformed children"
    check := do
      let chain : Chain U256 := .link 1 (.link 2 .nil)
      unless (ofVal (toVal chain) : Chain U256) = chain do throw "chain"
      let d ← deploy contract 1 100
      let (d, echoed) ← call d 1 (input "echo" (toVal sample))
      expect "transient mapping" echoed (.returned (wordBytes [21]))
      let (_, result) ← call d 1 (input "sumInput" (toVal sample))
      expect "memory fold" result (.returned (wordBytes [21]))
      let (d, installed) ← call d 1 (input "replace" (toVal sample))
      expect "replace" installed (.returned default)
      let base := BitVec.ofNat 256 (Layout.namespaceSlot (Named.name State))
      let slot := U256.ofBytes (Keccak.hash (wordBytes [base]))
      expect "count" (d.world.sload d.address base) 5
      let words : List U256 := [5 <<< 1, 9 <<< 1, 7 <<< 1,
        1 + (1 <<< 65), 1 + (2 <<< 1) + (3 <<< 65)]
      for (word, i) in words.zipIdx do
        expect "packed node" (d.world.sload d.address (slot + BitVec.ofNat 256 i)) word
      for (name, answer) in [("total", 21), ("left", 7), ("leaves", 3)] do
        let (_, actual) ← call d 1 (calldata name [] [])
        expect name actual (.returned (wordBytes [answer]))
      let bad : List Tree.Node := [.leaf 3, .branch 0 1]
      let (d, failed) ← call d 1 (input "replace" (toVal bad))
      expect "cycle" failed (.reverted (Failure.panic invalidTag).data)
      let (_, empty) ← call d 1 (input "replace" [])
      expect "no root" empty (.reverted (Failure.panic invalidTag).data)
      let (_, unchanged) ← call d 1 (calldata "total" [] [])
      expect "original value" unchanged (.returned (wordBytes [21]))
      let (d, _) ← call d 1 (calldata "pair" [.u128, .u128] [8, 9])
      let (_, answer) ← call d 1 (calldata "total" [] [])
      expect "built in code" answer (.returned (wordBytes [17])) }

/-- A dynamic payload alongside packed indices. There is one count,
one slot per tag and pair of indices, and one string head per node. -/
def texts : StoreOf TextTree := Store.named "example.text"

def length : Action [] U256 :=
  texts.fold { tip := fun t => pure t.toBytes.length, fork := fun x y => pure (x + y) }

def textContract : Contract := (Module.ofMethods [
  .procedure "save" [TextTree] fun x => texts.set x,
  .view "length" [] U256 length
]).deployed "TextTree"

def textScenario : Test :=
  { name := "recursive: dynamic payloads keep their own heads beside packed indices"
    check := do
      let d ← deploy textContract 1 100
      let x := TextTree.fork (.tip "alpha") (.tip "bravo and another thirty two bytes of text")
      let data := calldata "save" [TextTree] (Values.encode [TextTree] (toVal x, ()))
      let (d, result) ← call d 1 data
      expect "saved" result (.returned default)
      let (_, result) ← call d 1 (calldata "length" [] [])
      expect "combined lengths" result (.returned (wordBytes [47]))
      let base := BitVec.ofNat 256 (Layout.namespaceSlot "example.text")
      let slot := U256.ofBytes (Keccak.hash (wordBytes [base]))
      expect "node count" (d.world.sload d.address base) 3
      expect "root" (d.world.sload d.address (slot + 4)) (1 + (1 <<< 65)) }

end Tests.Recursive
