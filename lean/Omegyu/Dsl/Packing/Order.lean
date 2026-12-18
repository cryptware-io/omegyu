import Omegyu.Std.Storage.Packing.Layout
import Std.Data.HashMap.Basic

/-!
# Field order suggestions

The declaration order is the only one installed. The search is advisory.
It keeps a nested member intact, using its actual end at each alignment.
A suggestion is emitted only after checking the permutation and measuring
it with the same formats. An expensive search may omit a suggestion.
-/

namespace Omegyu.Deriving.Order

open Omegyu.Std.Packing

structure Item where
  name : String
  stop : Nat → Nat
  scalar : Option Nat := none
  deriving Inhabited

def count (xs : List Item) : Nat := slots (xs.foldl (fun atBit x => x.stop atBit) 0)

private structure Bin where
  space : Nat := 256
  members : List Item := []
  deriving Inhabited

private def width (i : Item) := i.scalar.getD 0

/-- Place the largest remaining field. Two bins with equal space have
identical continuations. Never try a second empty bin. -/
private def fill : List Item → Array Bin → StateM Nat (Option (Array Bin))
  | [], bins => pure (some bins)
  | x :: xs, bins => do
    if (← get) = 0 then return none
    modify (· - 1)
    let mut seen := []
    for b in bins, i in [:bins.size] do
      if b.space < width x || seen.contains b.space then continue
      seen := b.space :: seen
      let next := bins.set! i ⟨b.space - width x, x :: b.members⟩
      if let some answer ← fill xs next then return some answer
      if b.space = 256 || (← get) = 0 then break
    return none

private def scalarOrder (xs : List Item) (current : Nat) : Option (List Item) := Id.run do
  let sorted := xs.mergeSort fun a b => width a >= width b
  let minCount := max (slots (xs.map width).sum) (xs.countP fun x => width x > 128)
  for n in [minCount:current] do
    let (result, fuel) := (fill sorted (Array.replicate n {})).run 20000
    if let some bins := result then
      return some (bins.toList.flatMap fun b => b.members.reverse)
    if fuel = 0 then break
  return none

private structure Profile where
  item : Item
  index : Nat
  ends : Array Nat
  least : Nat

private def profile (x : Item) (i : Nat) : Profile :=
  let ends := (Array.range 256).map x.stop
  let least := (Array.range 256).foldl (fun n p => min n (ends[p]! - p)) (x.stop 0)
  ⟨x, i, ends, least⟩

private structure Search where
  seen : _root_.Std.HashMap Nat Nat := {}
  limit : Nat
  answer : Option (List Item) := none
  fuel : Nat := 20000

/-- Default formats are monotone in the cursor. At the same set of
remaining members, a later cursor cannot yield a smaller end. -/
private def visit : Nat → List Profile → Nat → Nat → Nat → List Item → StateM Search Unit
  | 0, _, _, pos, _, acc => do
    if slots pos < (← get).limit then
      modify fun s => { s with limit := slots pos, answer := some acc.reverse }
  | n + 1, xs, mask, pos, least, acc => do
    let s ← get
    if s.fuel = 0 || s.limit ≤ slots (pos + least) then return
    if let some p := s.seen[mask]? then
      if p ≤ pos then return
    set { s with seen := s.seen.insert mask pos, fuel := s.fuel - 1 }
    let mut tried := []
    for x in xs do
      if (← get).fuel = 0 || (← get).limit ≤ slots (pos + least) then break
      if tried.contains x.ends then continue
      tried := x.ends :: tried
      visit n (xs.filter (·.index != x.index)) (mask + 2 ^ x.index)
        (x.item.stop pos) (least - x.least) (x.item :: acc)

private def nestedOrder (xs : List Item) (current : Nat) : Option (List Item) :=
  let ps := xs.zipIdx.map fun (x,i) => profile x i
  let least := (ps.map (·.least)).sum
  let result := ((visit xs.length ps 0 0 least []).run {limit := current}).2
  if result.fuel = 0 && result.limit > slots least then none else result.answer

def suggest (xs : List Item) : Option (List Item) := do
  let current := count xs
  guard (current > 1)
  let out ← if xs.all (·.scalar.isSome) then scalarOrder xs current else nestedOrder xs current
  guard ((out.map (·.name)).mergeSort = (xs.map (·.name)).mergeSort)
  guard (count out < current)
  return out

end Omegyu.Deriving.Order
