import Omegyu.Dsl.Notation

/-!
# Lists in storage

A list is a shape, `e[]`: a count, and a structure of shape `e` at each
index below it.  The compiled contract keeps the count at the list's slot
and the elements one after another from the hash of that slot, as Solidity
keeps a storage array.  A list goes wherever a shape does: a root, a
mapping's value, a component of a product, an element of another list,
an alternative of a sum, in persistent or transient storage.

The operations take the list's place, so a part takes a list from its user
as a value; they are in `Ref`'s namespace, so a list `scores` is used as
`scores.push x`.  `length` reads the count.  `at` is the place of the
element at an index and fails from the count on; `getAt` and `setAt` read
and write a value there.  `grow` adds an element and gives its place;
`push` adds a value.  `pop` takes the last value away and names it;
`shrink` takes the last element away, whatever its shape.  `fold` runs
code at each element's place in order, and `toArray` is the values as an
array in memory.

The failures are Solidity's: `Panic(0x32)` for an index from the count on,
`Panic(0x31)` for `pop` and `shrink` of an empty list, and `Panic(0x11)`
for a count past `2 ^ 256 - 1`.  `pop` writes the type's zero where the
value it takes was, as Solidity's `pop` deletes it.  `shrink` writes only
the count: an element may hold mappings, which no code can clear, so the
place `grow` gives holds what an element at that index last held, as in
Solidity.

`List α` and `Array α` choose their element layout recursively. A
word can hold several narrow elements. An addressable child, including
another list, keeps a separate location. The length always counts
logical elements. Only the index into the data area changes.

`Omegyu/Std/Data/List/Law.lean` and `Omegyu/Std/Storage/Packing/Sequence/Law.lean`
prove that the operations act on the values a
state holds as the operations of a Lean list do, and write nothing outside
the list.
-/

namespace Omegyu.Std.List

open Omegyu.Dsl

/-- Solidity's panic for an index that is not below the count. -/
def outOfRange : Nat := 0x32

/-- Solidity's panic for a value taken from an empty array. -/
def empty : Nat := 0x31

end Omegyu.Std.List

namespace Omegyu.Ref

open Omegyu.Dsl Omegyu.Std.List

variable {V : Ty → Type} {ι : Operand} {e : Shape} {τ σ : Ty}

/-- The number of elements. -/
def length (l : Ref V (.list e)) : Code V ι (Expr V .u256) := l.count.load

/-- The place of the element at an index; fails from the count on. -/
def «at» (l : Ref V (.list e)) (i : Expr V .u256) : Code V ι (Ref V e) := do
  let n ← l.length
  let i ← i
  require i < n else panicWith outOfRange
  return l.item i

/-- The value at an index; fails from the count on. -/
def getAt (l : Ref V (.list (.value τ))) (i : Expr V .u256) : Code V ι (Expr V τ) := do
  (← l.at i).load

/-- Replaces the value at an index; fails from the count on. -/
def setAt (l : Ref V (.list (.value τ))) (i : Expr V .u256) (x : Expr V τ) : Code V ι Unit := do
  (← l.at i) ≔ x

/-- Adds an element after the last and gives its place. -/
def grow (l : Ref V (.list e)) : Code V ι (Ref V e) := do
  let n ← l.length
  l.count ≔ n + 1
  return l.item n

/-- Adds a value after the last. -/
def push (l : Ref V (.list (.value τ))) (x : Expr V τ) : Code V ι Unit := do
  (← l.grow) ≔ x

/-- Takes the last value away and names it; fails on an empty list. -/
def pop (l : Ref V (.list (.value τ))) : Code V ι (Expr V τ) := do
  let n ← l.length
  require n != 0 else panicWith empty
  let last ← n - 1
  let x ← (l.item last).load
  (l.item last) ≔ .const τ.zero
  l.count ≔ last
  return x

/-- Takes the last element away, writing only the count; fails on an empty
list. -/
def shrink (l : Ref V (.list e)) : Code V ι Unit := do
  let n ← l.length
  require n != 0 else panicWith empty
  l.count ≔ n - 1

/-- Runs code at each element's place in order, threading a value. -/
def fold (l : Ref V (.list e)) (init : α) (body : Ref V e → α → Code V ι α)
    {σ} [Expression V α σ] : Code V ι α := do
  let n ← l.length
  forRange n init fun i acc => body (l.item i) acc

/-- The values in order, as an array in memory. -/
def toArray (l : Ref V (.list (.value τ))) : Code V ι (Expr V (.array τ)) :=
  l.fold (Expr.const (τ := .array τ) []) fun p xs => do
    let x ← p.load
    return xs.push x

end Omegyu.Ref

/-! A list of a Lean type in storage (`Store V (List α)`) is a list of
places: its operations are those above, and `at` and `grow` give the store
of an element, with the element's own operations. -/

namespace Omegyu.Listing

variable {V : Ty → Type} {ι : Operand} {σ : Shape} {S : (Ty → Type) → Type}

/-- The element's handle for a known index. Use `at` to check the bound. -/
def item (l : Listing σ S V) (i : Expr V .u256) : S V :=
  l.child (l.toRef.item i)

/-- The store of the element at an index; fails from the count on. -/
def «at» (l : Listing σ S V) (i : Expr V .u256) : Code V ι (S V) := do
  return l.child (← Ref.at l.toRef i)

/-- Adds an element after the last and gives its store. -/
def grow (l : Listing σ S V) : Code V ι (S V) := do
  return l.child (← Ref.grow l.toRef)

/-- Traverse nested structures using the same handles as `at`. -/
def fold (l : Listing σ S V) (init : α) (body : S V → α → Code V ι α)
    {τ} [Expression V α τ] : Code V ι α :=
  l.toRef.fold init fun r => body (l.child r)

end Omegyu.Listing

namespace Omegyu.Std.Packing.Sequence

open Omegyu.Dsl

variable {V : Ty → Type} {ι : Operand} {t σ : Ty} {l : Lane.Total t}

def length (s : Sequence V l) : Code V ι (Expr V .u256) := s.base.length

def «at» (s : Sequence V l) (i : Expr V .u256) : Code V ι (Element V l) := do
  let n ← s.length
  let i ← i
  require i < n else panicWith Std.List.outOfRange
  return s.item i

def getAt (s : Sequence V l) (i : Expr V .u256) : Code V ι (Expr V t) := do
  (← s.at i).load

def setAt (s : Sequence V l) (i : Expr V .u256) (x : Expr V t) : Code V ι Unit := do
  (← s.at i).set x

def grow (s : Sequence V l) : Code V ι (Element V l) := do
  let n ← s.length
  s.base.count ≔ n + 1
  return s.item n

def push (s : Sequence V l) (x : Expr V t) : Code V ι Unit := do
  (← s.grow).set x

def shrink (s : Sequence V l) : Code V ι Unit := s.base.shrink

def pop (s : Sequence V l) : Code V ι (Expr V t) := do
  let n ← s.length
  require n != 0 else panicWith Std.List.empty
  let last ← n - 1
  let end_ := s.item last
  let x ← end_.load
  end_.set (.const t.zero)
  s.base.count ≔ last
  return x

def fold (s : Sequence V l) (init : α) (body : Element V l → α → Code V ι α)
    {σ} [Expression V α σ] : Code V ι α := do
  let n ← s.length
  forRange n init fun i acc => body (s.item i) acc

def toArray (s : Sequence V l) : Code V ι (Expr V (.array t)) :=
  s.fold (Expr.const (τ := .array t) []) fun p xs => do
    let x ← p.load
    return xs.push x

end Omegyu.Std.Packing.Sequence

namespace Omegyu.Std.Packing.Rows

variable {V : Ty → Type} {ι : Operand} {t σ : Ty} {l : Lane.Total t} {S : (Ty → Type) → Type}

def length (s : Rows V l S) : Code V ι (Expr V .u256) := s.data.length

def item (s : Rows V l S) (i : Expr V .u256) : S V :=
  s.bind (s.data.item i).focus

def «at» (s : Rows V l S) (i : Expr V .u256) : Code V ι (S V) := do
  return s.bind (← s.data.at i).focus

def grow (s : Rows V l S) : Code V ι (S V) := do
  return s.bind (← s.data.grow).focus

def shrink (s : Rows V l S) : Code V ι Unit := s.data.shrink

def fold (s : Rows V l S) (init : α) (body : S V → α → Code V ι α)
    {σ} [Expression V α σ] : Code V ι α :=
  s.data.fold init fun p => body (s.bind p.focus)

end Omegyu.Std.Packing.Rows

namespace Omegyu.Std.Packing.Cells

open Omegyu.Dsl

variable {V : Ty → Type} {ι : Operand} {t σ : Ty} {f : Schema t}

def length (s : Cells V f) : Code V ι (Expr V .u256) := s.base.length

def item (s : Cells V f) (i : Expr V .u256) : Cell V f := s.base.item i

def «at» (s : Cells V f) (i : Expr V .u256) : Code V ι (Cell V f) := s.base.at i

def grow (s : Cells V f) : Code V ι (Cell V f) := s.base.grow

def shrink (s : Cells V f) : Code V ι Unit := s.base.shrink

def getAt (s : Cells V f) (i : Expr V .u256) : Code V ι (Expr V t) := do
  (← s.at i).load

def setAt (s : Cells V f) (i : Expr V .u256) (x : Expr V t) : Code V ι Unit := do
  (← s.at i).set x

def push (s : Cells V f) (x : Expr V t) : Code V ι Unit := do
  (← s.grow).set x

def pop (s : Cells V f) : Code V ι (Expr V t) := do
  let n ← s.length
  require n != 0 else panicWith Std.List.empty
  let last ← n - 1
  let x ← (s.item last).load
  f.clear (s.item last)
  s.base.count.set last
  return x

def fold (s : Cells V f) (init : α) (body : Cell V f → α → Code V ι α)
    {σ} [Expression V α σ] : Code V ι α :=
  s.base.fold init body

def toArray (s : Cells V f) : Code V ι (Expr V (.array t)) :=
  (Indexed.whole f.access).array.read s.base

end Omegyu.Std.Packing.Cells
