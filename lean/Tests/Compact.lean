import Omegyu.Std.Storage.Packing.Sequence.Law
import Omegyu.Dsl.Packing
import Tests.Packing.Alternatives
import Omegyu.Check
import Tests.Unit

/-!
# Packed elements below dynamically addressed parents

Compare raw storage, decoded Lean state and calls to the compiled
contract. Both regions use the same root slot and different values.
-/

namespace Tests.Compact

open Omegyu Omegyu.Dsl Omegyu.Check

example : Shape.of (Array (Array U64)) = .list (.list (.value .u256)) := rfl
example : Action.On (Array (Array U64)) [U64] Unit := fun s x => do
  (← s.grow).push x
  (← (← s.at 0).at 0).set x
  (← s.at 0).setAt 0 x

example : Action.On (List (Array (Address → Array (List U64)))) [U64] Unit := fun s x => do
  let r ← s.at 0
  let m ← r.at 1
  let values ← m[caller].grow
  values.push x

structure Row where
  items : Array U64
  deriving Storable

example : Shape.of (Array Row) = Shape.of (Array (Array U64)) := rfl

structure Table where
  count : U128
  limit : U128
  rows : Array Row
  deriving Storable

example : (Shape.of Table).span = 2 := rfl
example : Action.On (Array (Address → Array Table)) [U64] Unit := fun s x => do
  let t ← (← s.at 1)[caller].at 0
  (← t.rows.at 2).items.push x

example : Action.On (Array Row) [] U64 := fun rows => do
  rows.fold 0 fun row total => row.items.fold total fun cell n => do
    return n + (← cell.load)

structure SeriesState where
  amounts : AtSlot 9 (List U64)
  flags : AtSlot 9 (Array Bool) .transient
  deriving Storage

def series : Contract := (Module.ofMethods [
  .procedure "add" [U64] fun x => SeriesState.store.amounts.push x,
  .procedure "set" [U256, U64] fun i x => SeriesState.store.amounts.setAt i x,
  .view "get" [U256] U64 fun i => SeriesState.store.amounts.getAt i,
  .view "items" [] (Array U64) SeriesState.store.amounts.toArray,
  .returning "pop" [] U64 SeriesState.store.amounts.pop,
  .procedure "flag" [Bool] fun b => SeriesState.store.flags.push b,
  .view "readFlag" [U256] Bool fun i => SeriesState.store.flags.getAt i
]).deployed "Series"

private def dataSlot (key : U256) : U256 :=
  (bytesWords (Keccak.hash (wordBytes [key])) 0 1).headD 0

private def step (d : Deployed) (name : String) (types : List Ty) (args : List U256)
    (result : Ended := .returned .empty) : Except String Deployed := do
  let (d, r) ← call d 1 (calldata name types args)
  expect name r result
  return d

def compact : Test :=
  { name := "packing: list writes, clearing, bounds and bit-sized array elements"
    check := do
      let mut d ← deploy series 1 101
      let empty := Ended.reverted (Failure.panic 0x31).data
      let bounds := Ended.reverted (Failure.panic 0x32).data
      d ← step d "pop" [] [] empty
      for i in [1:6] do
        d ← step d "add" [.u64] [BitVec.ofNat 256 i]
      let base := dataSlot 9
      let packed : U256 := 1 ||| (2 <<< 64) ||| (3 <<< 128) ||| (4 <<< 192)
      expect "length" (d.world.sload d.address 9) 5
      expect "first four" (d.world.sload d.address base) packed
      expect "fifth" (d.world.sload d.address (base + 1)) 5
      d ← step d "get" [.u256] [5] bounds
      d ← step d "set" [.u256, .u64] [5, 9] bounds
      d ← step d "set" [.u256, .u64] [1, 7]
      d ← step d "get" [.u256] [1] (.returned (wordBytes [7]))
      d ← step d "items" [] [] (.returned (wordBytes [32, 5, 1, 7, 3, 4, 5]))
      d ← step d "pop" [] [] (.returned (wordBytes [5]))
      d ← step d "pop" [] [] (.returned (wordBytes [4]))
      expect "cleared whole bucket" (d.world.sload d.address (base + 1)) 0
      expect "cleared high element" (d.world.sload d.address base) (1 ||| (7 <<< 64) ||| (3 <<< 128))
      for x in [1, 0, 1] do
        d ← step d "flag" [.bool] [x]
      d ← step d "readFlag" [.u256] [1] (.returned (wordBytes [0]))
      expect "three flags in three bits" (d.world.transient.getD (d.address, base) 0) 5
      let saved := SeriesState.read d.state
      expect (α := List U64) "list" saved.amounts [1, 7, 3]
      expect (α := Array Bool) "array" saved.flags #[true, false, true] }

structure Matrix where
  rows : AtSlot 3 (Array (Array U64))
  scratch : AtSlot 3 (Array (Array U64)) .transient
  deriving Storage

def addRow : Action.On (Array (Array U64)) [U64] Unit := fun rows x => do
  let row ← rows.grow
  row.push x

def matrix : Contract := (Module.ofMethods [
  .procedure "addRow" [U64] (addRow Matrix.store.rows),
  .procedure "scratchRow" [U64] (addRow Matrix.store.scratch),
  .procedure "append" [U256, U64] fun i x => do (← Matrix.store.rows.at i).push x,
  .procedure "edit" [U256, U256, U64] fun i j x => do (← Matrix.store.rows.at i).setAt j x,
  .procedure "scratchAppend" [U256, U64] fun i x => do (← Matrix.store.scratch.at i).push x,
  .view "readRow" [U256] (Array U64) fun i => do (← Matrix.store.rows.at i).toArray
]).deployed "Matrix"

def nested : Test :=
  { name := "packing: nested uint64 arrays in both regions, independent rows across a word boundary"
    check := do
      let mut d ← deploy matrix 1 102
      for i in [1, 8] do
        d ← step d "addRow" [.u64] [i]
        d ← step d "scratchRow" [.u64] [i + 10]
      for i in [2, 3, 4, 5] do
        d ← step d "append" [.u256, .u64] [0, i]
        d ← step d "scratchAppend" [.u256, .u64] [1, i + 10]
      let bounds := Ended.reverted (Failure.panic 0x32).data
      d ← step d "edit" [.u256, .u256, .u64] [0, 5, 99] bounds
      d ← step d "edit" [.u256, .u256, .u64] [2, 0, 99] bounds
      d ← step d "edit" [.u256, .u256, .u64] [0, 3, 9]
      d ← step d "readRow" [.u256] [0] (.returned (wordBytes [32, 5, 1, 2, 3, 9, 5]))
      let rows := dataSlot 3
      let first := dataSlot rows
      let second := dataSlot (rows + 1)
      let saved := d.world.sload d.address
      let scratch := fun slot => d.world.transient.getD (d.address, slot) 0
      expect "lengths" [saved 3, saved rows, saved (rows + 1)] [2, 5, 1]
      expect "scratch lengths" [scratch 3, scratch rows, scratch (rows + 1)] [2, 1, 5]
      expect "row 0" (saved first) (1 ||| (2 <<< 64) ||| (3 <<< 128) ||| (9 <<< 192))
      expect "row 0 next word" (saved (first + 1)) 5
      expect "row 1" (saved second) 8
      expect "scratch row 0" (scratch first) 11
      expect "scratch row 1" (scratch second) (18 ||| (12 <<< 64) ||| (13 <<< 128) ||| (14 <<< 192))
      expect "scratch row 1 next word" (scratch (second + 1)) 15
      let state := Matrix.read d.state
      expect (α := Array (Array U64)) "decoded matrix" state.rows #[#[1, 2, 3, 9, 5], #[8]]
      expect (α := Array (Array U64)) "decoded scratch" state.scratch #[#[11], #[18, 12, 13, 14, 15]] }

/-- A two-word image, addressed relative to the row. -/
structure Packet where
  units : U128
  price : U128
  serial : U64
  deriving Value

structure Batch where
  packets : AtSlot 4 (Array (Array Packet))
  deriving Storage

def batches : Contract := (Module.ofMethods [
  .procedure "row" [] (do let _ ← Batch.store.packets.grow),
  .procedure "append" [U256, U128, U128, U64] fun i x y z => do
    (← Batch.store.packets.at i).push (Packet.Expr.mk x y z),
  .procedure "edit" [U256, U256, U128, U128, U64] fun i j x y z => do
    (← Batch.store.packets.at i).setAt j (Packet.Expr.mk x y z),
  .view "read" [U256, U256] Packet fun i j => do (← Batch.store.packets.at i).getAt j,
  .view "allPackets" [U256] (Array Packet) fun i => do (← Batch.store.packets.at i).toArray,
  .returning "pop" [U256] Packet fun i => do (← Batch.store.packets.at i).pop
]).deployed "Batches"

example : Shape.of (Array (Array Packet)) =
    .list (.list (.value (Std.Packing.layout (Ty.of Packet)).storage)) := rfl
example : (Std.Packing.layout (Ty.of Packet)).storage.size = 2 := rfl

inductive Choice where
  | none
  | fill (packet : Packet)
  deriving Storable

example : Action.On (List (Array Choice)) [Choice] Choice := fun l e => do
  let choices ← l.at 0
  choices.push e
  (← choices.at 0).set e
  choices.pop

structure Message where
  first : U64
  second : U64
  text : String
  deriving Value

example : (Std.Packing.layout (Ty.of Message)).storage.size = 2 := rfl
example : Action.On (Array Message) [Message] Message := fun l x => do
  l.push x
  l.getAt 0

def multiword : Test :=
  { name := "packing: independently replaceable multiword elements under a nested array"
    check := do
      let mut d ← deploy batches 1 103
      let bounds := Ended.reverted (Failure.panic 0x32).data
      d ← step d "row" [] []
      d ← step d "row" [] []
      d ← step d "append" [.u256, .u128, .u128, .u64] [0, 1, 2, 3]
      d ← step d "append" [.u256, .u128, .u128, .u64] [0, 4, 5, 6]
      d ← step d "append" [.u256, .u128, .u128, .u64] [1, 7, 8, 9]
      d ← step d "read" [.u256, .u256] [0, 2] bounds
      d ← step d "edit" [.u256, .u256, .u128, .u128, .u64] [0, 2, 10, 11, 12] bounds
      d ← step d "edit" [.u256, .u256, .u128, .u128, .u64] [0, 1, 10, 11, 12]
      d ← step d "allPackets" [.u256] [0] (.returned (wordBytes [32, 2, 1, 2, 3, 10, 11, 12]))
      let base := dataSlot (dataSlot 4)
      let read := d.world.sload d.address
      expect "four consecutive words" [read base, read (base + 1), read (base + 2), read (base + 3)]
        [1 ||| (2 <<< 128), 3, 10 ||| (11 <<< 128), 12]
      let xs : Array (Array Packet) := (Batch.read d.state).packets
      expect "decoded nested contents" (xs.map (·.map Packet.serial)) #[#[3, 12], #[9]]
      d ← step d "pop" [.u256] [0] (.returned (wordBytes [10, 11, 12]))
      let read := d.world.sload d.address
      expect "cleared whole image" [read (base + 2), read (base + 3)] [0, 0]
      d ← step d "pop" [.u256] [0] (.returned (wordBytes [1, 2, 3]))
      d ← step d "pop" [.u256] [0] (.reverted (Failure.panic 0x31).data)
      let _ ← step d "read" [.u256, .u256] [1, 0] (.returned (wordBytes [7, 8, 9])) }

/-- A replaceable payload nested in an addressable sequence. Its
head spans one slot even before packing the array data. -/
structure Payload where
  xs : Array U64
  deriving Value

inductive Envelope (α : Type) where
  | empty
  | send (value : α)
  deriving Storable

structure Carrier (α : Type) where
  item : α
  deriving Storable

structure RowStore where
  rows : AtSlot 12 (Array Payload)
  carrier : AtSlot 13 (Carrier Payload)
  envelope : AtSlot 14 (Envelope Payload) .transient
  deriving Storage

def save : Action [Payload] Unit := fun p => do
  RowStore.store.rows.push p
  RowStore.store.carrier.item.set p
  RowStore.store.envelope.set (Envelope.Expr.send (α := Payload) p)

def rowStore : Contract := (Module.ofMethods [
  .procedure "save" [Payload] save,
  .procedure "edit" [Payload] fun p => RowStore.store.rows.setAt 0 p,
  .returning "pop" [] Payload RowStore.store.rows.pop,
  .view "get" [U256] Payload fun i => RowStore.store.rows.getAt i,
  .view "current" [] Payload RowStore.store.carrier.item.load,
  .view "pending" [] (Ty.of (Envelope Payload)) RowStore.store.envelope.load
]).deployed "RowStore"

private def rowInput (name : String) (x : Payload) : ByteArray :=
  calldata name [Payload] (Values.encode [Payload] (toVal x, ()))

def copied : Test :=
  { name := "arrays: copied rows under a list, a generic record and a sum"
    check := do
      let d ← deploy rowStore 1 113
      let a : Payload := ⟨#[1, 2, 3, 4, 5]⟩
      let b : Payload := ⟨#[6, 7]⟩
      let (d, first) ← call d 1 (rowInput "save" a)
      expect "new row" first (.returned default)
      let (d, second) ← call d 1 (rowInput "save" b)
      expect "next row" second (.returned default)
      let area := fun i => U256.ofBytes (Keccak.hash (wordBytes [i]))
      let rows := area 12
      let head : U256 := 1 ||| (2 <<< 64) ||| (3 <<< 128) ||| (4 <<< 192)
      let pair : U256 := 6 ||| (7 <<< 64)
      expect "first head" (d.world.sload d.address (area rows)) head
      expect "last word" (d.world.sload d.address (area rows + 1)) 5
      expect "second row" (d.world.sload d.address (area (rows + 1))) pair
      expect "record" (d.world.sload d.address (area 13)) pair
      expect "variant" (d.world.transient.getD (d.address, area 15) 0) pair
      let (d, edit) ← call d 1 (rowInput "edit" b)
      expect "overwrite" edit (.returned default)
      expect "unused lanes" (d.world.sload d.address (area rows)) pair
      let (_, get) ← call d 1 (calldata "get" [.u256] [0])
      expect "updated" get (.returned (wordBytes (Values.encode [Payload] (toVal b, ()))))
      let (d, removed) ← call d 1 (calldata "pop" [] [])
      expect "removed" removed (.returned (wordBytes (Values.encode [Payload] (toVal b, ()))))
      expect "child count cleared" (d.world.sload d.address (rows + 1)) 0
      expect "sibling count" (d.world.sload d.address rows) 2
      expect "length" (d.world.sload d.address 12) 1 }

/-- A whole value uses the same layout at a root or under an arbitrary key.
A public tuple need not derive mutable field projections to benefit. -/
structure Price where
  amount : U128
  time : U64
  live : Bool
  deriving Value

structure ValuesAt where
  price : AtSlot 4 Price
  quotes : AtSlot 2 (U256 → Price)
  rows : AtSlot 3 (U256 → Payload)
  scratch : AtSlot 2 (U256 → Price) .transient
  samples : AtSlot 3 Payload .transient
  deriving Storage

def wholeValues : Contract := (Module.ofMethods [
  .procedure "save" [U256, Price, Payload] fun i x row => do
    ValuesAt.store.price ≔ x
    ValuesAt.store.quotes[i] ≔ x
    ValuesAt.store.rows[i] ≔ row
    ValuesAt.store.scratch[i] ≔ x
    ValuesAt.store.samples ≔ row,
  .view "price" [] Price ValuesAt.store.price.load,
  .view "quote" [U256] Price fun i => ValuesAt.store.quotes[i].load,
  .view "scratch" [U256] Price fun i => ValuesAt.store.scratch[i].load,
  .view "row" [U256] Payload fun i => ValuesAt.store.rows[i].load,
  .view "samples" [] Payload ValuesAt.store.samples.load
]).deployed "WholeValues"

example : (Shape.of Price).span = 1 := rfl
example : (Shape.of (Carrier Price)).span = 1 := rfl
example : Shape.of (U256 → Price) = .map .u256 (.value .u256) := rfl
example : Shape.of (U256 → Payload) = .map .u256 (Shape.of Payload) := rfl
example : (Shape.of (Vector U64 4)).span = 1 := rfl
example : (Shape.of (Val (.sum [.unit]))).span = 0 := rfl
example : (Shape.of (Val (.tuple [.array .u64, .u64, .u64]))).span = 2 := rfl

private def keySlot (i base : U256) : U256 :=
  U256.ofBytes (Keccak.hash (wordBytes [i, base]))

def whole : Test :=
  { name := "packing: whole values at roots and mapping entries in both regions"
    check := do
      let d ← deploy wholeValues 1 114
      let save := fun (i : U256) (p : Price) (row : Payload) =>
        calldata "save" [.u256, Price, Payload]
          (Values.encode [.u256, Price, Payload] (i, toVal p, toVal row, ()))
      let returned := fun row : Payload =>
        Ended.returned (wordBytes (Values.encode [Payload] (toVal row, ())))
      let a : Price := ⟨19, 42, true⟩
      let row : Payload := ⟨#[1, 2, 3, 4, 5]⟩
      let (d, ok) ← call d 1 (save 7 a row)
      expect "save" ok (.returned default)
      let snapshot := ValuesAt.read d.state
      expect "decoded root" snapshot.price.amount 19
      expect "decoded entry" (snapshot.quotes 7).time 42
      expect "decoded row" (snapshot.rows 7).xs row.xs
      expect "decoded scratch" (snapshot.scratch 7).live true
      expect "decoded samples" snapshot.samples.xs row.xs
      let price : U256 := 19 ||| (42 <<< 128) ||| (1 <<< 192)
      let head : U256 := 1 ||| (2 <<< 64) ||| (3 <<< 128) ||| (4 <<< 192)
      let saved := d.world.sload d.address
      let scratch := fun slot => d.world.transient.getD (d.address, slot) 0
      let key := keySlot 7 2
      let base := keySlot 7 3
      expect "root" [saved 4, saved 5, saved 6] [price, 0, 0]
      expect "mapping" [saved key, saved (key + 1), scratch key] [price, 0, price]
      expect "nested" [saved base, saved (dataSlot base), saved (dataSlot base + 1)] [5, head, 5]
      expect "nested transient" [scratch 3, scratch (dataSlot 3), scratch (dataSlot 3 + 1)] [5, head, 5]
      let other : Payload := ⟨#[8, 9, 10]⟩
      let (d, ok) ← call d 1 (save 8 ⟨11, 12, false⟩ other)
      expect "other key" ok (.returned default)
      let d ← step d "price" [] [] (.returned (wordBytes [11, 12, 0]))
      let d ← step d "quote" [.u256] [7] (.returned (wordBytes [19, 42, 1]))
      let d ← step d "scratch" [.u256] [7] (.returned (wordBytes [19, 42, 1]))
      let d ← step d "row" [.u256] [7] (returned row)
      let d ← step d "samples" [] [] (returned other)
      let small : Payload := ⟨#[6, 7]⟩
      let (d, ok) ← call d 1 (save 7 ⟨9, 8, false⟩ small)
      expect "overwrite" ok (.returned default)
      expect "shorter count" (d.world.sload d.address base) 2
      expect "cleared high lanes" (d.world.sload d.address (dataSlot base)) (6 ||| (7 <<< 64))
      let d ← step d "row" [.u256] [7] (returned small)
      expect "other row" ((ValuesAt.read d.state).rows 8).xs other.xs }

/-- The copied member exposes its scalar to the next field in one
region and to the preceding field in the other. -/
structure Samples where
  values : Array U64
  time : U64
  deriving Value

structure Header where
  time : U64
  values : Array U64
  deriving Value

structure CheckedRow where
  row : Samples
  count : U128
  deriving Storable

structure MixedState where
  live : AtSlot 5 CheckedRow
  scratch : AtSlot 5 (U128 × Header) .transient
  deriving Storage

def mixedFields : Contract := (Module.ofMethods [
  .procedure "save" [Samples, Header] fun xs ys => do
    MixedState.store.live.row ≔ xs
    MixedState.store.scratch.snd ≔ ys,
  .procedure "count" [U128] fun n => do
    MixedState.store.live.count ≔ n
    MixedState.store.scratch.fst ≔ n,
  .view "row" [] Samples MixedState.store.live.row.load,
  .view "header" [] Header MixedState.store.scratch.snd.load
]).deployed "MixedFields"

structure ReservedRow (α : Type) where
  marker : AtSlot 1 U256
  row : α
  count : U128
  deriving Storable

example : (Shape.of CheckedRow).span = 2 := rfl
example : (Shape.of (Samples × U128)).span = 2 := rfl
example : (Shape.of (U128 × Header)).span = 2 := rfl
example : (Shape.of (ReservedRow Samples)).span = 3 := rfl
example : (Shape.of (Vector Samples 2 × U128)).span = 3 := rfl
example : (Shape.of (U64 × Envelope Header)).span = 2 := rfl

example : Action.On (Array (U64 × Envelope Header)) [Envelope Header] Unit := fun rows e => do
  (← rows.grow).snd ≔ e

def mixed : Test :=
  { name := "packing: replace a copied member and preserve its neighbor in both regions"
    check := do
      let d ← deploy mixedFields 1 115
      let save := fun (xs : Samples) (ys : Header) =>
        calldata "save" [Samples, Header] (Values.encode [Samples, Header] (toVal xs, toVal ys, ()))
      let a : Samples := ⟨#[1, 2, 3, 4, 5], 17⟩
      let b : Header := ⟨42, #[6, 7, 8]⟩
      let d ← step d "count" [.u128] [11]
      let (d, ok) ← call d 1 (save a b)
      expect "replace" ok (.returned default)
      let inspect := fun (d : Deployed) (n first second : U256) => do
        let scratch := fun i => d.world.transient.getD (d.address, i) 0
        expect "after array" (d.world.sload d.address 6) (first ||| (n <<< 64))
        expect "before array" (scratch 5) (n ||| (second <<< 128))
        expect "no extra word" (d.world.sload d.address 7, scratch 7) (0, 0)
      inspect d 11 17 42
      let scratch := fun i => d.world.transient.getD (d.address, i) 0
      expect "counts" (d.world.sload d.address 5, scratch 6) (5, 3)
      expect "second data word" (d.world.sload d.address (dataSlot 5 + 1)) 5
      expect "scratch data" (scratch (dataSlot 6)) (6 ||| (7 <<< 64) ||| (8 <<< 128))
      let d ← step d "count" [.u128] [23]
      inspect d 23 17 42
      let d ← step d "row" [] [] (.returned (wordBytes (Values.encode [Samples] (toVal a, ()))))
      let d ← step d "header" [] [] (.returned (wordBytes (Values.encode [Header] (toVal b, ()))))
      let (d, ok) ← call d 1 (save ⟨#[9], 0⟩ ⟨3, #[]⟩)
      expect "shorten" ok (.returned default)
      inspect d 23 0 3
      let state := MixedState.read d.state
      expect "saved host values" (state.live.row.values, state.live.count) (#[9], 23)
      expect "scratch host values" (state.scratch.snd.values, state.scratch.fst) (#[], 23) }

/-- A sum derives its storage after specializing its payload. Whole
values can overlay their alternatives. A map must survive a tag change. -/
abbrev Book := ((Address → U64) × U64) × U128

example : (Shape.of (Envelope U64)).span = 1 := rfl
example : (Shape.of (Envelope Book)).span = 3 := rfl
example : (Shape.of (Option (Address → U64))).span = 2 := rfl
example : (Shape.of (Except U32 U64)).span = 1 := rfl
example : (Shape.of (U32 ⊕ Book)).span = 4 := rfl
example : True := by
  fail_if_success have := Shape.of (Envelope (BitVec 257))
  fail_if_success have := Shape.of (Array (Option (BitVec 257)))
  trivial

open Tests.Packing.Alternatives (Variant)

structure Held where
  saved : AtSlot 5 (Envelope Book)
  scratch : AtSlot 5 (Variant (Address → U64)) .transient
  deriving Storage

private def put : Action.On (Envelope Book) [U64, U128] Unit := fun s n t => do
  let p := (← s.select (Envelope.send.alt (α := Book))).as Book
  p.fst.fst[caller] ≔ n
  p.fst.snd ≔ n + 1
  p.snd ≔ t

def held : Contract := (Module.ofMethods [
  .procedure "save" [U64, U128] fun n t => do
    put Held.store.saved n t
    let r ← Held.store.scratch.select (Variant.live.alt (α := Address → U64))
    let p := r.as (Variant.live.Payload (Address → U64))
    p.book[caller] ≔ n + 2
    p.low ≔ n + 3
    p.high ≔ t + 1,
  .procedure "hide" [] do
    let _ ← Held.store.saved.select (Envelope.empty.alt (α := Book))
    pure (),
  .returning "restore" [] U64 do
    let p := (← Held.store.saved.select (Envelope.send.alt (α := Book))).as Book
    p.fst.fst[caller].load
]).deployed "Held"

def retained : Test :=
  { name := "packing: a generic sum retains a nested product and mapping across tag changes"
    check := do
      let mut d ← deploy held 1 102
      let key := U256.ofBytes (Keccak.hash (wordBytes [1, 6]))
      for n in ([11, 19] : List U256) do
        let t := (1 <<< 121) + n
        d ← step d "save" [.u64, .u128] [n, t]
        d ← step d "hide" [] []
        expect "inactive" (d.world.sload d.address 5) 0
        let tmp := fun i => d.world.transient.getD (d.address, i) 0
        expect "transient" (tmp 5, tmp key, tmp 7) (1, n + 2, (n + 3) ||| ((t + 1) <<< 64))
        let snapshot := Held.read d.state
        let .live book low high := (snapshot.scratch : Variant (Address → U64))
          | throw "transient alternative hidden"
        expect "decoded constructor" (book 1, low, high)
          ((n + 2).setWidth 64, (n + 3).setWidth 64, (t + 1).setWidth 128)
        let .empty := (snapshot.saved : Envelope Book)
          | throw "inactive alternative visible"
        d ← step d "restore" [] [] (.returned (wordBytes [n]))
        let saved := d.world.sload d.address
        expect "restored" (saved 5, saved key, saved 7) (1, n, (n + 1) ||| (t <<< 64))
        let .send p := ((Held.read d.state).saved : Envelope Book)
          | throw "active alternative hidden"
        expect "decoded" (p.1.1 1, p.1.2, p.2)
          (n.setWidth 64, (n + 1).setWidth 64, t.setWidth 128) }

end Tests.Compact
