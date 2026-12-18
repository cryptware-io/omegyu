import Examples.Storage.ExplicitLayout
import Omegyu.Std.Storage.Packing.Law
import Omegyu.Compile.Law.Sound.Lowered
import Omegyu.Check
import Tests.Unit

/-!
# Packed storage at explicit slots

Check the field layout, instantiate the lowering laws for the example and
inspect raw words after multiple calls in the same transaction.
-/

namespace Tests.Packing

open Omegyu Omegyu.Dsl Omegyu.Std Omegyu.Check Examples.ExplicitLayout

/-- Association of an ordered product changes neither the bit cursor
nor the complete storage size, even when the members have side data. -/
example (a b c : Ty) :
    (Packing.layout (.tuple [.tuple [a, b], c])).stop =
      (Packing.layout (.tuple [a, .tuple [b, c]])).stop ∧
    (Packing.layout (.tuple [.tuple [a, b], c])).storage.size =
      (Packing.layout (.tuple [a, .tuple [b, c]])).storage.size :=
  Packing.Fields.layout_regroup [] [] rfl

/-- One discriminator bit, one flag and two small values. The leaves
of the sum overlap. The next record starts immediately after them. -/
private def sample : Ty := .tuple [.sum [.u128, .tuple [.u64, .u64]], .bool, .u64]

private def fmt := Packing.layout sample

/-- The first 194 bits suffice. Even with independent placement for
each constructor and any unbroken tag, one fewer bit is impossible. -/
example : (Packing.Request.ofType sample).Fits 0 194 :=
  (Packing.layout_tight sample _ _).mpr (by decide)

example : ¬ (Packing.Request.ofType sample).Fits 0 193 := by
  rw [Packing.layout_tight]
  decide

example : fmt.storage = .u256 := rfl
example : fmt.stop 0 = 194 := rfl

example (x : sample.denote) : fmt.decode (fmt.encode x) = x :=
  fmt.decode_encode (Packing.Check.holds (check := fmt.check) rfl x)

example : fmt.encode (.inr (7, 9, ()), true, 0, ()) =
    (1 ||| (7 <<< 1) ||| (9 <<< 65) ||| (1 <<< 129) : U256) := rfl

/-- A field never takes a tail and the next word. A smaller following
field cannot be moved back across it. -/
example : (Packing.layout (.tuple [.u128, .u64, .u128, .u64, .u64, .u64])).storage.size = 3 := rfl
example : (Packing.layout (.tuple [.u128, .u128, .u64, .u64, .u64, .u64])).storage.size = 2 := rfl
example : (Packing.layout (.tuple [.address, .bool, .int 64])).storage.size = 1 := rfl
example : (Packing.layout (.vector .u64 5)).storage.size = 2 := rfl
example : (Packing.layout (.tuple [.u64, .string, .u64])).storage.size = 2 := rfl

/-- A nested array needs a head in addition to the two inline
words. Its own contents have a separate budget at the next level. -/
private def nestedRow (t : Ty) := Packing.Measured.value (.tuple [.array t, .u128, .u128, .u64])

example (t : Ty) (n k : Nat) :
    (nestedRow t).request.Batch (nestedRow t).side n k ↔ n * 3 ≤ k := by
  have separate : ¬ Packing.Lane.Shareable (nestedRow t).toFormat :=
    fun h => Bool.noConfusion (show false = true from h.2.2)
  rw [← (nestedRow t).indexed_words, (nestedRow t).separate_words separate,
    Packing.Format.storage_size]
  simp only [nestedRow, Packing.Measured.value, Packing.layout, Packing.layouts,
    Packing.Fields.tuple, Packing.Fields.stop, Packing.Format.direct, id_eq]
  rfl

example (n : Nat) : (Packing.Measured.value .unit).indexed.dataWords n = 0 := by
  rw [Packing.Measured.separate_words _ (by decide)]
  exact Nat.mul_zero n

open Omegyu.Std.Packing in
example (n k : Nat) :
    Covers (Entries.of U64).info n k ↔ (Request.ofType .u64).Batch (layout .u64).side n k :=
  Entries.value_capacity (α := U64) (t := .u64) (decode := id) rfl n k

open Omegyu.Std.Packing in
example {α : Type} [Storable α σ S] (n k : Nat) :
    Covers (Entries.of (Array α)).info n k ↔ n ≤ k := by
  rw [Entries.independent_capacity (α := Array α) rfl (fun _ h => nomatch h)]
  exact (congrArg (· ≤ k) (Nat.mul_one n)).to_iff

structure Dense where
  a : U64
  b : U128
  c : U64
  deriving Storable

example : Dense.Fields.c.offset = 192 := rfl

structure Mixed where
  upper : U128
  low : AtBit 0 U128
  deriving Storable

example : Mixed.Fields.upper.offset = 128 := rfl
example : Mixed.Fields.low.offset = 0 := rfl

/-- Reservations are deliberately written in descending order. The
automatic fields fill the gap up to the last aligned start for a U64. -/
structure Reserved where
  last : AtBit 448 U64
  base : AtSlot 0 U256
  first : U128
  second : U64
  deriving Storable

example : (Shape.of Reserved).span = 2 := rfl
example : Reserved.Fields.first.offset = 0 := rfl
example : Reserved.Fields.second.offset = 128 := rfl
example : Reserved.Fields.last.offset = 192 := rfl
example : 256 + Reserved.Fields.last.offset = 448 := Reserved.Positions.last.1

section
open Packing.Reservation

private def reservedBits : List Interval := [⟨448, 512⟩, ⟨0, 256⟩]

private theorem orderBits :
    ordered reservedBits = [⟨0, 256⟩, ⟨448, 512⟩] := by
  simp [ordered, reservedBits]

example : (plan Space.value reservedBits [.u128, .u64]).map Prod.snd =
    [⟨256, 384⟩, ⟨384, 448⟩] := by
  rw [plan, orderBits]
  rfl

/-- Adding a single bit makes a third word necessary for every legal
placement with these pins and declaration order. -/
example (ys : List (Ty × Interval))
    (h : Schedule Space.value reservedBits 0 [.u128, .u64, .bool] ys) :
    3 ≤ words reservedBits ys := by
  have bound := plan_minimal h
  rw [plan, orderBits] at bound
  exact bound

end

example : (Std.Packing.checked [⟨128, 128⟩, ⟨0, 128⟩]).isSome := by decide
example : (Std.Packing.checked [⟨128, 128⟩, ⟨1, 128⟩]).isSome = false := by decide
example : (Std.Packing.checked [⟨0, 257⟩]).isSome = false := by decide

example : True := by
  fail_if_success
    have : Std.Packing := { fields := [⟨0, 64⟩, ⟨63, 32⟩] }
  fail_if_success
    have : Std.Packing := { fields := [⟨255, 2⟩] }
  fail_if_success
    have : Std.Packing.Field Totals.packing 64 := ⟨⟨0, by decide⟩, 1, by decide⟩
  fail_if_success
    have : Action [U128] Unit := fun x => State.store.batch.count.set x
  fail_if_success
    have : Action [U64] Unit := record State.store.batch
  fail_if_success
    have : Action.On Bool [U128] Unit := record
  fail_if_success
    have : Action.On Totals [U64] Unit := record
  trivial

open Compile.Sim

theorem lowered : LoweredSound contract :=
  Compile.runtime_lowered _

/-- Independently computed with `cast index-erc7201 example.totals`. -/
def slot : U256 := 0xfc2015387d0e3b75f5b5705781c582951404c49eb63788868cad6640be10a200

def checkWords (d : Deployed) (life current : U256) : Except String Unit := do
  expect "persistent namespace" (d.world.sload d.address slot) life
  expect "transient slot" (d.world.transient.getD (d.address, 7) 0) current
  expect "unused persistent slot" (d.world.sload d.address 7) 0
  expect "unused transient slot" (d.world.transient.getD (d.address, slot) 0) 0

def scenario : Test :=
  { name := "packing: lifetime and batch totals at explicit slots"
    check := do
      let d ← deploy contract 1 100
      let (d, _) ← call d 1 (calldata "add" [.u128] [5])
      checkWords d ((5 <<< 128) + 1) ((5 <<< 128) + 1)
      let (d, _) ← call d 1 (calldata "add" [.u128] [2])
      checkWords d ((7 <<< 128) + 2) ((7 <<< 128) + 2)
      let (_, subtotal) ← call d 1 (calldata "subtotal" [] [])
      expect "subtotal" subtotal (.returned (wordBytes [7]))
      let fresh :=
        { d with
          world := { d.world with transient := {} }
          state := { d.state with transient := fun _ => 0 } }
      let (d, _) ← call fresh 1 (calldata "add" [.u128] [4])
      checkWords d ((11 <<< 128) + 3) ((4 <<< 128) + 1)
      let (_, total) ← call d 1 (calldata "total" [] [])
      expect "total" total (.returned (wordBytes [11]))
      let (d, r) ← call d 1 (calldata "add" [.u128] [BitVec.ofNat 256 (2 ^ 128 - 1)])
      expect "overflow" r (.reverted (Failure.panic 0x11).data)
      checkWords d ((11 <<< 128) + 3) ((4 <<< 128) + 1) }

/-- warning: Tests.Packing.Awkward uses 3 slots for packed fields. An optimal order uses 2 slots:
a, c, b, d, e, f. Declaration order was kept. -/
#guard_msgs (whitespace := lax) in
structure Awkward where
  a : U128
  b : U64
  c : U128
  d : U64
  e : U64
  f : U64
  deriving Storable

example : (Shape.of Awkward).span = 3 := rfl
example : Awkward.Fields.c.offset = 0 := rfl
example : Awkward.Fields.d.offset = 128 := rfl

/-- error: b at bit 193 would cross a slot boundary -/
#guard_msgs in
structure Split where
  b : AtBit 193 U64
  deriving Storable

/-- error: b overlaps a packed field -/
#guard_msgs in
structure Overlap where
  a : AtBit 256 U128
  b : AtBit 383 U64
  deriving Storable

structure Quote where
  price : U128
  amount : U64
  deriving Value

inductive Order where
  | cancel
  | buy (quote : Quote)
  | sell (amount : U128)
  deriving Storable

/-- The first slot holds a flag, tag and the beginning of the quote.
The amount and the seller share the next slot. -/
structure Book where
  serial : U64
  active : Bool
  order : Order
  seller : Address
  deriving Storable

example : (Shape.of Book).span = 2 := rfl
example : (Shape.of Order).span = 1 := rfl
example : Book.Fields.order.offset = 65 := rfl
example : Book.Fields.seller.offset = 320 := rfl

structure Batch (α : Type) where
  openForOrders : Bool
  orders : Vector α 2
  deriving Value, Storable

example : (Shape.of (Batch Order)).span = 2 := rfl
example : (Shape.of (Compact (Quote × Bool))).span = 1 := rfl

structure MixedBook where
  key : BitVec 23
  sign : I128
  live : Bool
  books : Address → Book
  text : String
  deriving Storable

example : (Shape.of MixedBook).span = 3 := rfl

structure Books where
  saved : AtSlot 11 Book
  current : AtSlot 11 Book .transient
  deriving Storage

def writeBook : Action.On Book [U128, U64] Unit := fun s price amount => do
  s.active.set true
  s.seller.set caller
  s.order.set (Order.Expr.buy (Quote.Expr.mk price amount))
  s.serial += 1

def orders : Contract := (Module.ofMethods [
  .procedure "write" [U128, U64] fun price amount => do
    writeBook Books.store.saved price amount
    writeBook Books.store.current price (amount + 1),
  .view "order" [] Order Books.store.saved.order.load,
  .procedure "cancel" [] (do Books.store.saved.order.set Order.Expr.cancel)
]).deployed "Orders"

def nested : Test :=
  { name := "packing: nested alternatives and neighboring fields across two shared words"
    check := do
      let d ← deploy orders 1 100
      let (d, result) ← call d 7 (calldata "write" [.u128, .u64] [42, 3])
      expect "write" result (.returned .empty)
      let word : U256 := 1 + (1 <<< 64) + (1 <<< 65) + (42 <<< 67)
      expect "first" (d.world.sload d.address 11) word
      expect "second" (d.world.sload d.address 12) (3 + (7 <<< 64))
      expect "transient first" (d.world.transient.getD (d.address, 11) 0) word
      expect "transient second" (d.world.transient.getD (d.address, 12) 0) (4 + (7 <<< 64))
      let (_, result) ← call d 7 (calldata "order" [] [])
      expect "wire value" result (.returned (wordBytes [1, 42, 3, 0]))
      let (d, result) ← call d 7 (calldata "cancel" [] [])
      expect "cancel" result (.returned .empty)
      let (_, result) ← call d 7 (calldata "order" [] [])
      expect "changed alternative" result (.returned (wordBytes [0, 0, 0, 0]))
      expect "serial and flag" (d.world.sload d.address 11 &&& ((1 <<< 67) - 1)) (1 + (1 <<< 64))
      expect "seller" (d.world.sload d.address 12 >>> 64) 7
      expect "still transient" (d.world.transient.getD (d.address, 11) 0) word }

/-- All 225 bits fit in one slot. The ABI uses the high bits for the
four-byte identifier. In storage the same bits start at bit zero. -/
structure Header where
  magic : Bytes4
  owner : Address
  delta : I32
  active : Bool
  deriving Storable

example : (Shape.of Header).span = 1 := rfl
example : Header.Fields.magic.offset = 0 := rfl
example : Header.Fields.owner.offset = 32 := rfl
example : Header.Fields.delta.offset = 192 := rfl
example : Header.Fields.active.offset = 224 := rfl

def header : StoreOf Header := Store.root _

def headerContract : Contract := (Module.ofMethods [
  .procedure "store" [Bytes4, I32] fun magic delta => do
    header.owner.set caller
    header.magic.set magic
    header.delta.set delta
    header.active.set true,
  .view "read" [] Bytes4 header.magic.load,
  .view "delta" [] I32 header.delta.load,
  .view "owner" [] Address header.owner.load
]).deployed "Header"

def fixed : Test :=
  { name := "packing: byte order, a signed integer, an address and one flag"
    check := do
      let mut d ← deploy headerContract 1 100
      let loc := BitVec.ofNat 256 (Layout.namespaceSlot (Named.name Header))
      for (magic, delta) in ([(0x31200942, -43), (0x0080ff01, 123)] : List (U256 × U256)) do
        let data := calldata "store" [Bytes4, I32] [magic <<< 224, delta]
        let (next, saved) ← call d 7 data
        d := next
        expect "store" saved (.returned .empty)
        let word := magic ||| (7 <<< 32) ||| ((delta &&& 0xffffffff) <<< 192) ||| (1 <<< 224)
        expect "header" (d.world.sload d.address loc) word
        for (name, value) in [("read", magic <<< 224), ("delta", delta), ("owner", 7)] do
          let (_, out) ← call d 7 (calldata name [] [])
          expect name out (.returned (wordBytes [value])) }

/-- The same declaration can carry values or an independently mutable
mapping. Widths are known only at instantiation. -/
structure Duo (α β : Type) where
  left : α
  right : β
  deriving Storable

example : (Shape.of (Duo U128 U128)).span = 1 := rfl
example : (Shape.of (Duo U256 Bool)).span = 2 := rfl
example : (Shape.of (Duo Order Bool)).span = 1 := rfl
example : (Shape.of (Duo U64 (Address → U256))).span = 2 := rfl

structure Around (α : Type) where
  a : U64
  b : Bool
  middle : α
  c : U64
  d : Bool
  deriving Storable

example : (Shape.of (Around Bool)).span = 1 := rfl
example : (Shape.of (Around (Address → U256))).span = 3 := rfl
example : (Shape.of (Around (List U64))).span = 3 := rfl

example : Action.On (Around (Address → U256)) [U256] Unit := fun s x => do
  s.b.set true
  s.middle[caller] ≔ x
  s.d.set false

structure Registers where
  saved : AtSlot 4 (Duo U128 U128)
  scratch : AtSlot 4 (Duo U128 U128) .transient
  deriving Storage

def registers : Contract := (Module.ofMethods [
  .procedure "store" [U128, U128] fun x y => do
    Registers.store.saved.right ≔ y
    Registers.store.saved.left ≔ x
    Registers.store.scratch.left ≔ y
    Registers.store.scratch.right ≔ x,
  .view "left" [] U128 Registers.store.saved.left.load,
  .view "right" [] U128 Registers.store.saved.right.load
]).deployed "Registers"

def generic : Test :=
  { name := "packing: parameterized projections in both storage regions"
    check := do
      let mut d ← deploy registers 1 100
      for (x, y) in ([(7, 11), (0, 19)] : List (U256 × U256)) do
        let (next, out) ← call d 1 (calldata "store" [.u128, .u128] [x, y])
        expect "store" out (.returned .empty)
        d := next
        expect "persistent" (d.world.sload d.address 4) (x ||| (y <<< 128))
        expect "transient" (d.world.transient.getD (d.address, 4) 0) (y ||| (x <<< 128))
        let saved := (Registers.read d.state).saved
        expect "decoded" (saved.left, saved.right) (x.setWidth 128, y.setWidth 128)
        for (method, value) in [("left", x), ("right", y)] do
          let (_, result) ← call d 1 (calldata method [] [])
          expect method result (.returned (wordBytes [value])) }

end Tests.Packing
