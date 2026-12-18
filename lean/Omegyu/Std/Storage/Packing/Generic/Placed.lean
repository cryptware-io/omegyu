import Omegyu.Std.Storage.Packing.Generic

/-!
# Relative addresses in open records

First reserve the explicit intervals. Insert each field at its physical
address, retaining a typed function that restores constructor order.
Attach the same columns as an unpinned record. Only a fully checked
group can become a shared block.
-/

namespace Omegyu.Std.Packing.Generic

open Omegyu.Std.Packing.Reservation

inductive Anchor where
  | auto
  | bit (offset : Nat)
  | slot (base : Nat)

variable {P : Shape → Type 1} {α : Type} {s S} [Storable α s S]

/-- The result of the merge is indexed by the declaration, regardless
of the physical order of the two fields. -/
inductive Row : (Shape → Type 1) → Type 2 where
  | nil : Row (fun _ => PUnit)
  | cons {P Q : Shape → Type 1} {α : Type} {s S} [Storable α s S]
      (column : Column α) (name : String) (offset : Nat) (tail : Row Q)
      (join : ∀ {σ}, Field σ α → Q σ → P σ) : Row P

def Row.insert {P : Shape → Type 1} (c : Column α) (name : String) (p : Nat) (row : Row P) : Row (More P α) :=
  match row with
  | .nil => .cons c name p .nil Prod.mk
  | @Row.cons _ _ _ _ _ _ d key q tail join =>
    if p < q then .cons c name p (.cons d key q tail join) Prod.mk
    else .cons d key q (tail.insert c name p) fun y (x, ys) => (x, join y ys)

/-- Leave whole words unused before appending the next block. -/
def Append.skip (a : Append P) (n : Nat) : Append P :=
  if n = 0 then a else ((a (.gap n) .raw).map Prod.fst).append

/-- A reserved group must fit its assigned range even if the fallback is shorter. -/
def Builder.checked (b : Builder P) : Option (Record P) :=
  if b.dedicated then some b.direct else b.pending.packed? true

/-- Carry the base slot of the pending block. Insert gaps only between
blocks. A new member in an existing block uses its local bit offset. -/
def Row.build {P A : Shape → Type 1} (row : Row P) (b : Builder A) (base : Nat) :
    Option (Record (fun σ => P σ × A σ)) :=
  match row with
  | .nil => (b.checked).map fun r => r.map fun xs => (⟨⟩, xs)
  | @Row.cons _ _ _ _ _ _ c name p tail join => do
    let end_ := base * 256 + b.pending.stop
    if p < end_ then none
    let first := p / 256
    let (g, origin) ← if first < slots end_ then pure (b.pending, base) else do
      let a ← if b.pending.ranges.isEmpty then pure b.pending.append else do
        pure (← b.checked).append
      pure (empty (a.skip (first - slots end_)), first)
    let next := c.attach g name (p - origin * 256)
    let start := if next.pending.ranges.isEmpty then slots (c.space.stop p) else origin
    let rest ← tail.build next start
    return rest.map fun (ys, x, xs) => (join x ys, xs)

/-- A delayed insertion sees all the reservations, including later
fields in the declaration. -/
structure Plan (P : Shape → Type 1) where
  reserved : List Interval
  Columns : Shape → Type 1
  fields : List Interval → Nat × Row Columns
  project : ∀ {σ}, Columns σ → P σ

def Plan.empty : Plan (fun _ => PUnit) :=
  ⟨[], fun _ => PUnit, fun _ => (0, .nil), id⟩

/-- Keep physical placement independent from reconstruction of records. -/
def Plan.map {Q : Shape → Type 1} (b : Plan P) (f : ∀ {σ}, P σ → Q σ) : Plan Q :=
  ⟨b.reserved, b.Columns, b.fields, fun xs => f (b.project xs)⟩

private def Plan.insert (b : Plan P) (c : Column α) (name : String)
    (reserved : List Interval) (position : List Interval → Nat → Nat × Nat) :
    Plan (More P α) where
  reserved := reserved
  Columns := More b.Columns α
  fields rs :=
    let (cursor, row) := b.fields rs
    let (next, start) := position rs cursor
    (next, row.insert c name start)
  project xs := (xs.1, b.project xs.2)

def Plan.atom (b : Plan P) (α : Type) {s S} [Storable α s S] (name : String) :
    Plan (More P α) :=
  let c := Column.of α
  b.insert c name b.reserved fun rs cursor =>
    let a := c.space.available cursor rs
    (a.stop, a.start)

def Plan.traversal : Traversal Plan := ⟨@Plan.map, @Plan.atom⟩

/-- Keep the reservations ordered as they arrive. The decision on the
specialized type has to reduce during instance search. -/
def reserve (x : Interval) : List Interval → List Interval
  | [] => [x]
  | y :: ys => if x.start ≤ y.start then x :: y :: ys else y :: reserve x ys

def Plan.fixed (b : Plan P) (c : Column α) (name : String) (p : Nat) :
    Option (Plan (More P α)) :=
  let stop := c.space.stop p
  if p % 256 + c.space.first.val ≤ 256 ∧ p < 2 ^ 256 * 256 ∧ stop ≤ 2 ^ 256 * 256 then
    some (b.insert c name (reserve ⟨p, stop⟩ b.reserved) fun _ cursor => (cursor, p))
  else none

def Plan.add (b : Plan P) (α : Type) {s S} [Storable α s S] (name : String) :
    Anchor → Option (Plan (More P α))
  | .slot n => b.fixed (Column.direct α) name (n * 256)
  | .bit p =>
    let c := Column.of α
    match c with
    | .shared .. => b.fixed c name p
    | .separate .. => none
  | .auto => some (traversal.add b α name)

def Plan.finish (b : Plan P) : Option (Record P) := do
  let (_, row) := b.fields b.reserved
  let r ← row.build start 0
  if r.shape.span ≤ 2 ^ 256 then return r.map fun xs => b.project xs.1
  else none

/-- Recheck pins using the actual prefix spans of the emitted shape. -/
def verify (r : Option (Record P)) (ok : Record P → Prop) [DecidablePred ok] :
    Option {x : Record P // ok x} :=
  r.bind fun x => if h : ok x then some ⟨x, h⟩ else none

end Omegyu.Std.Packing.Generic
