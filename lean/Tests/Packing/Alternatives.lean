import Omegyu.Std.Data.List
import Omegyu.Dsl.Packing
import Omegyu.Dsl.Sums

/-!
# Constructor payloads and product boundaries

The same ordered fields appear in a record, a pair and a constructor.
Check both interpretations of a sum, and propagate invalid positions
through the same parents that accept valid ones.
-/

namespace Tests.Packing.Alternatives

open Omegyu Omegyu.Dsl

structure Row (α : Type) where
  left : α
  right : α
  deriving Storable, Value

structure Book where
  entries : Address → U64
  count : U64
  deriving Storable

inductive Choice (α : Type) where
  | first (x : U64) (y : α)
  | second (a : α)
  deriving Storable

inductive Fixed where
  | none
  | row (pair : U64 × U64)
  deriving Storable

-- A whole sum needs one tag and the largest payload.
example : (Shape.of Fixed).span = 1 := rfl
example : (Shape.of (Choice U32)).span = 1 := rfl
example : (Shape.of (Choice (U32 × U64))).span = 1 := rfl
example : (Shape.of (Option (U64 × U64))).span = 1 := rfl
example : (Shape.of (Except U32 (Row U64))).span = 1 := rfl
example : (Shape.of (U64 ⊕ Row U64)).span = 1 := rfl
example : (Shape.of (Option (Option (U64 × U64)))).span = 1 := rfl
example : Action.On (Option (Row U256)) [] Unit := fun s =>
  s.set (Option.Expr.none (α := Row U256))

-- Independent alternatives retain all fields while inactive.
inductive Split where
  | data (one : U64) (two : U64)
  | index (m : Address → U64)
  deriving Storable

inductive Multi (α : Type) where
  | data (one : α) (two : U64)
  | index (m : Address → U64)
  deriving Storable

inductive Bare (α : Type) where
  | one : α → U64 → Bare α
  | two : (Address → α) → Bare α
  deriving Storable

inductive Variant (α : Type) where
  | empty
  | live (book : α) (low : U64) (high : U128)
  deriving Storable

example : (Shape.of Split).span = 3 := rfl
example : (Shape.of (Multi U64)).span = (Shape.of Split).span := rfl
example : (Shape.of (Multi Book)).span = 4 := rfl
example : (Shape.of (Bare U32)).span = 3 := rfl
example : (Shape.of (Choice (Address → U64))).span = 4 := rfl
example : (Shape.of (Variant (Address → U64))).span = 3 := rfl
example : Action.On (Option (Array U64)) [U64] Unit := fun s n => do
  let a := (← s.select (Option.some.alt (α := Array U64))).as (Array U64)
  a.push n

inductive Pinned (n : Nat) where
  | data (one : AtBit n U64) (two : AtBit 0 U64)
  | index (m : Address → U64)
  deriving Storable

structure Located where
  x : AtSlot 0 U64
  y : U64
  deriving Storable, Value

structure Deep where
  child : Located
  deriving Storable, Value

example : (Shape.of (Pinned 64)).span = 3 := rfl
example : (Shape.of (Pinned 256)).span = 4 := rfl
example : Storable.replaceable Deep = false := rfl
example : Action.On (Pinned 64) [U64] Unit := fun s n => do
  let p := (← s.select (Pinned.data.alt (n := 64))).as (Pinned.data.Payload 64)
  p.one ≔ n
  p.two ≔ n
example : True := by
  fail_if_success have := Shape.of (Pinned 32)
  fail_if_success have := Shape.of (Array (Option (Pinned 32)))
  fail_if_success have := Shape.of (Array (Multi (BitVec 257)))
  trivial

end Tests.Packing.Alternatives
