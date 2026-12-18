import Omegyu.Std.Storage.Packing.Sequence.Capacity
import Omegyu.Std.Storage.Packing.Generic.Projection.Law
import Omegyu.Dsl.Packing
import Omegyu.Check
import Tests.Unit

/-!
# Mutable records in shared storage

One handler updates a standalone record, a field, an array element
and both sides of a parameterized pair in transient storage.
-/

namespace Tests.Packing.Records
open Omegyu Omegyu.Dsl Omegyu.Check

structure Duo where
  x : U32
  y : U32
  deriving Storable

example (s : State) (p : Place (Shape.of Duo)) :
    (s.as Duo p).y = Duo.Fields.y.read (s.view p) := by
  have fields := Duo.Groups.projections.read s p
  exact congrArg Prod.fst fields

example {V} (r : Ref V (Shape.of Duo)) :
    (Storable.store Duo r).x = Focus.part Duo.Fields.x r := by
  have fields := Duo.Groups.projections.store r
  exact congrArg (fun pair => pair.2.1) fields

-- The law covers loads and writes. The caller sees the neighboring
-- field through its ordinary Lean projection.
open Omegyu.Std.Packing.Generic in
example {c : Context} {r : Ref Ty.denote (Shape.of Duo)} {p : Place (Shape.of Duo)}
    (resolved : r.eval c = .ok p) :
    Binding.scalar .u32 id c (Storable.store Duo r).x (fun s => (s.as Duo p).x)
      (fun s u => State.Kept p s u ∧ (u.as Duo p).y = (s.as Duo p).y) := by
  have law := Implements.shared (Binding.leaf_satisfies .u32 id) Duo.Fields.x
  have field := Duo.Groups.projections.access (fun x => x.2.1) (fun x => x.2.1) law
  apply field resolved
  intro s u frame
  exact ⟨frame.1, frame.2 Duo.Fields.y.toPart (by decide)⟩

open Omegyu.Std.Packing.Generic in
example {n : Nat} (room : ((Plan.Demand.empty.add U32 .auto).add U32 .auto).Fits n) :
    (Shape.of Duo).span ≤ n := Duo.Groups.span_le room

open Omegyu.Std.Packing in
example (n k : Nat) :
    let b := Binding.of Duo rfl
    Covers (Entries.of Duo).info n k ↔ (Request.ofType b.ty).Batch (layout b.ty).side n k := by
  intro b
  exact Entries.row_capacity b rfl rfl (by decide +kernel) n k

-- Checked indexing returns the two public handles. A write keeps
-- the other member, all other rows and the length.
open Omegyu.Std.Packing in
example {c : Context} {r : Ref Ty.denote (Shape.of (Array Duo))}
    {p : Place (Shape.of (Array Duo))} (resolved : r.eval c = .ok p) :
    let b := Binding.of Duo rfl
    let lane : Lane.Total b.ty := ⟨Lane.of (layout b.ty) (by decide +kernel), layout_total _⟩
    let update : Binding.Law Duo Duo.At :=
      Binding.updates .u32 id Duo.y (fun _ h => h.y) (fun x y => { x with y })
    Rows.Members lane Array.toList update c (Storable.store (Array Duo) r)
      (fun s => s.as (Array Duo) p) (State.Kept p) := by
  intro b lane update
  have path : Binding.Member .u32 id b.members Duo.y
      (fun _ h => h.y) (fun x y => { x with y }) :=
    .record (.right .here)
  exact Rows.access path.satisfies lane List.toArray Array.toList (fun _ => by simp)
    resolved _ fun _ _ h => h

-- A hand-written handle can expose fields in a different order.
private structure Reversed (V : Ty → Type) where
  y : Focus V .u32
  x : Focus V .u32

private def reversed : Binding Duo Reversed :=
  (Binding.of Duo rfl).withHandle (fun _ h => ⟨h.y, h.x⟩)
    (fun _ h => (h.x, h.y)) (fun _ _ => rfl)

example : reversed.Satisfies
    (Binding.updates .u32 id Duo.y (fun _ h => h.y) (fun a y => { a with y })) := by
  apply Binding.Member.satisfies
  exact .view (.record (.right .here))

structure Many where
  a : Duo
  b : Duo
  c : Duo
  d : Duo
  deriving Storable

example : (Binding.of Many rfl).Satisfies
    (Binding.updates .u32 id (fun x => x.c.y) (fun _ h => h.c.y)
      (fun x y => { x with c := { x.c with y } })) := by
  apply Binding.Member.satisfies
  exact .record (.right (.left (.record (.right .here))))

structure Bucket (α : Type) where
  left : α
  right : α
  deriving Storable

-- A selected record supplies all its field laws, including those of
-- its children, without a separate proof for each layer.
open Omegyu.Std.Packing in
example {c : Context} {r : Ref Ty.denote (Shape.of (List (Bucket Duo)))}
    {p : Place (Shape.of (List (Bucket Duo)))} (resolved : r.eval c = .ok p) :
    let b := Binding.of (Bucket Duo) rfl
    let lane : Lane.Total b.ty := ⟨Lane.of (layout b.ty) (by decide +kernel), layout_total _⟩
    Rows.Members lane id b.members.law c (Storable.store (List (Bucket Duo)) r)
      (fun s => s.as (List (Bucket Duo)) p) (State.Kept p) := by
  intro b lane
  exact Rows.access b.satisfies lane id id (fun _ => rfl) resolved _ fun _ _ h => h

-- Compare the generated layout with any legal placement, for every
-- instantiation of the field type.
open Omegyu.Std.Packing.Generic in
example (α : Type) {s S} [Storable α s S] {n : Nat}
    (room : ((Plan.Demand.empty.add α .auto).add α .auto).Fits n) :
    (Bucket.Groups.record α).shape.span ≤ n :=
  Bucket.Groups.span_le (α := α) room

/-- Resolve the width after specialization, including below mappings
and fields of other records. -/
structure Sized (width : Nat) where
  bits : BitVec width
  deriving Storable

example : Shape.of Address = .value .address := rfl
example : Shape.of (BitVec 160) = .value .address := rfl
example : (Shape.of (BitVec 31 × BitVec 225)).span = 1 := rfl
example : (Shape.of (BitVec 31 × BitVec 226)).span = 2 := rfl
example : (Shape.of (Bucket (Sized 128))).span = 1 := rfl
example : (Shape.of (Bucket (Sized 129))).span = 2 := rfl

example : Action.On (Bucket (Address → Sized 64)) [Address, U64] Unit :=
  fun s k x => do s.left[k].bits ≔ x

example : True := by
  fail_if_success have := Shape.of (BitVec 257)
  fail_if_success have := Shape.of (Sized 257)
  fail_if_success have := Shape.of (Array (List (Bucket (Sized 257))))
  fail_if_success have := Shape.of (Bucket (Address → U64 × Sized 257))
  fail_if_success have := Shape.of (Array (Bucket (Sized 257 × Bool)))
  trivial

structure State where
  saved : AtSlot 5 Many
  rows : AtSlot 12 (Array Duo)
  other : AtSlot 5 (Bucket (Duo × Duo)) .transient
  cache : AtSlot 12 (List (Duo × Duo)) .transient
  deriving Storage

def update : Action.On Duo [U32] Unit := fun p x => do
  p.y ≔ x
  p.x ≔ x + 1

def contract : Contract := (Module.ofMethods [
  .procedure "store" [U32] fun x => do
    let s := State.store
    update s.saved.d x
    update s.saved.a (x + 2)
    update s.saved.c (x + 4)
    update s.saved.b (x + 6)
    update s.other.left.snd x
    update s.other.right.fst (x + 4)
    update (← s.rows.grow) x
    let p ← s.cache.grow
    update p.fst x
    update p.snd (x + 4),
  .procedure "edit" [U256, U32] fun i x => do
    (← State.store.rows.at i).y ≔ x,
  .view "sum" [] U32 do
    State.store.rows.fold (0 : Expr _ .u32) fun p z => do return z + (← p.x.load) + (← p.y.load)
]).deployed "Addressed"

example : (Shape.of Many).span = 1 := rfl
example : (Shape.of (Bucket (Bucket Duo))).span = 1 := rfl
example : Many.Fields.c.offset = 128 := rfl

private def stride {s : Shape} : StorageInfo s → Nat
  | .packedList _ bits => bits
  | _ => 0

example : stride (StorageInfo.of (Array Duo)) = 64 := rfl
example : stride (StorageInfo.of (Array (BitVec 31))) = 31 := rfl
example : stride (StorageInfo.of (List (Bucket Duo))) = 128 := rfl

/-- An instance cannot claim a constructor preserves both fields
when its projection drops one of them. -/
example : True := by
  fail_if_success
    have : Option (Binding Duo (fun V => Focus V .u32 × Focus V .u32)) :=
      Binding.record (fun x : U32 × U32 => Duo.mk x.1 x.1)
        (fun p => (p.x, p.y)) (fun _ => rfl)
        (some ((Binding.leaf .u32 id).product (Binding.leaf .u32 id)))
  trivial

structure Wrapped (α : Type) where
  value : α
  deriving Storable

structure PairField where
  pair : U64 × U64
  deriving Storable

example : (Shape.of (U64 × U64)).span = 1 := rfl
example : (Shape.of PairField).span = 1 := rfl
example : (Shape.of (Wrapped (U64 × U64))).span = 1 := rfl
example : (Shape.of (Bucket (Duo × Duo))).span = 1 := rfl
example : stride (StorageInfo.of (List (Duo × Duo))) = 128 := rfl
example : stride (StorageInfo.of (Array (U64 × U32 × U32))) = 128 := rfl

example : Action.On PairField [U64] Unit := fun p v => do
  p.pair.fst ≔ v
  p.pair.snd ≔ v + 1

example : Action.On (Wrapped ((Address → U64) × Duo)) [U64] Unit := fun p v => do
  p.value.fst[caller] ≔ v
  update p.value.snd 7

example : stride (StorageInfo.of (List (Wrapped (Wrapped U32)))) = 32 := rfl

structure Offset where
  a : AtBit 32 U32
  b : U32
  deriving Storable

example : (Shape.of (Bucket Offset)).span = 2 := rfl
example : stride (StorageInfo.of (Array Offset)) = 0 := rfl
example : (Shape.of (Bucket (Address → Duo))).span = 2 := rfl

/-- The first child field still fits the tail of slot zero. The
second starts at bit zero of the next slot. -/
structure Shifted where
  a : Address
  b : U64
  c : Duo
  d : U128
  deriving Storable

example : Shifted.Fields.c.offset = 224 := rfl
example : Shifted.Fields.d.offset = 288 := rfl
example : (Shape.of Shifted).span = 2 := rfl

example : Action.On (List (Array (Address → Bucket Duo))) [U32] Unit := fun rows x => do
  let row ← rows.at 0
  let entry ← row.at 0
  update entry[caller].right x

private def encode (x : U256) : U256 := x + 1 ||| (x <<< 32)

private def data : U256 :=
  (bytesWords (Keccak.hash (wordBytes [12])) 0 1).headD 0

def scenario : Test :=
  { name := "packing: update a record member in a shared word and indexed rows"
    check := do
      let mut d ← deploy contract 1 100
      for x in ([1, 2, 3, 4, 5] : List U256) do
        let (next, out) ← call d 1 (calldata "store" [.u32] [x])
        expect "store" out (.returned .empty)
        d := next
        let saved := d.world.sload d.address
        let scratch := fun i => d.world.transient.getD (d.address, i) 0
        expect "saved" (saved 5) (encode (x + 2) ||| (encode (x + 6) <<< 64) |||
          (encode (x + 4) <<< 128) ||| (encode x <<< 192))
        expect "next slot" (saved 6) 0
        expect "scratch" (scratch 5) ((encode x <<< 64) ||| (encode (x + 4) <<< 128))
        expect "lengths" (saved 12, scratch 12) (x, x)
      let pair := fun x => encode x ||| (encode (x + 4) <<< 64)
      expect "first two pairs" (d.world.transient.getD (d.address, data) 0)
        (pair 1 ||| (pair 2 <<< 128))
      expect "fifth pair" (d.world.transient.getD (d.address, data + 2) 0) (pair 5)
      for i in ([2, 3] : List U256) do
        let (next, out) ← call d 1 (calldata "edit" [.u256, .u32] [i, 10])
        expect "edit" out (.returned .empty)
        d := next
      let (_, rejected) ← call d 1 (calldata "edit" [.u256, .u32] [5, 0])
      expect "bounds" rejected (.reverted (Failure.panic 0x32).data)
      expect "four records" (d.world.sload d.address data)
        (encode 1 ||| (encode 2 <<< 64) ||| (4 <<< 128) ||| (10 <<< 160) |||
          (5 <<< 192) ||| (10 <<< 224))
      expect "fifth" (d.world.sload d.address (data + 1)) (encode 5)
      let rows : Array Duo := (State.read d.state).rows
      expect "decoded" (rows.map fun row => (row.x, row.y)) #[(2,1), (3,2), (4,10), (5,10), (6,5)]
      let (_, total) ← call d 1 (calldata "sum" [] [])
      expect "sum" total (.returned (wordBytes [48])) }

/-- Automatic and explicit placement can choose exactly the same starting
bit. The pinned field comes first in the declaration. -/
structure Pinned where
  c : AtBit 224 Duo
  a : Address
  b : U64
  d : U128
  deriving Storable

example : (Shape.of Pinned).span = 2 := rfl
example : Pinned.Fields.c.offset = Shifted.Fields.c.offset := rfl
example : Pinned.Fields.a.offset = 0 := rfl
example : Pinned.Fields.b.offset = 160 := rfl
example : Pinned.Fields.d.offset = 288 := rfl

structure Isolated where
  pair : AtBit 576 (Bucket Duo)
  deriving Storable

example : (Shape.of Isolated).span = 3 := rfl
example : 512 + Isolated.Fields.pair.offset = 576 := Isolated.Positions.pair.1

/-- error: child at bit 240 would cross a slot boundary -/
#guard_msgs in
structure Split where
  child : AtBit 240 Duo
  deriving Storable

/-- error: collides overlaps a packed field -/
#guard_msgs in
structure Overlap where
  child : AtBit 224 Duo
  collides : AtBit 287 Bool
  deriving Storable

/-- error: table needs an inline layout for AtBit. Use AtSlot for an independent base -/
#guard_msgs in
structure MappingPin where
  table : AtBit 32 (Address → Duo)
  deriving Storable

structure Anchored (α : Type) where
  c : AtBit 224 α
  a : Address
  b : U64
  d : U128
  deriving Storable

-- Use the same specification when the first field has an explicit offset.
open Omegyu.Std.Packing.Generic in
example (α : Type) {s S} [Storable α s S] {n : Nat}
    (valid : (Anchored.Groups.record α).isSome = true)
    (room : ((((Plan.Demand.empty.add α (.bit 224)).add Address .auto).add U64 .auto).add
      U128 .auto).Fits n) :
    ((Anchored.Groups.record α).get valid).val.shape.span ≤ n :=
  Anchored.Groups.span_le (α := α) valid room

example : (Shape.of (Anchored Duo)).span = 2 := rfl
example : True := by
  fail_if_success have := Shape.of (Anchored U64)
  fail_if_success have := Shape.of (Array (Anchored (Address → U64)))
  trivial

structure Extent (n : Nat) (α : Type) where
  flag : AtBit n Bool
  child : AtBit 192 α
  book : AtSlot 3 (Address → α)
  next : U64
  deriving Storable

example : (Shape.of (Extent 255 U32)).span = 4 := rfl
example : True := by
  fail_if_success have := Shape.of (Extent 255 U64)
  fail_if_success have := Shape.of (Extent 255 U128)
  trivial

example : Action.On (Extent 255 U32) [U32] Unit := fun r x => do
  r.book[caller] ≔ x
  r.child ≔ x
  r.next ≔ 7

structure Namespaced (α : Type) where
  a : AtNamespace "example.totals" α
  b : U128
  deriving Storable

example : (Shape.of (Namespaced Duo)).span =
    0xfc2015387d0e3b75f5b5705781c582951404c49eb63788868cad6640be10a201 := by decide +kernel

structure Places where
  saved : AtSlot 8 (Anchored Duo)
  scratch : AtSlot 8 (Anchored Duo) .transient
  deriving Storage

def assign : Action.On (Anchored Duo) [U32] Unit := fun p x => do
  p.a ≔ caller
  p.b ≔ 3
  p.d ≔ 9
  update p.c x

def pins : Contract := (Module.ofMethods [
  .procedure "set" [U32] fun x => do
    assign Places.store.saved x
    assign Places.store.scratch (x + 1),
  .procedure "edit" [U32] fun x => do Places.store.saved.c.y ≔ x,
  .view "y" [] U32 Places.store.saved.c.y.load
]).deployed "Pins"

def pinScenario : Test :=
  { name := "packing: position a mutable pair across two words in both regions"
    check := do
      let mut d ← deploy pins 1 100
      for n in ([10, 21] : List U256) do
        let (next, written) ← call d 7 (calldata "set" [.u32] [n])
        expect "set" written (.returned .empty)
        let (post, edited) ← call next 7 (calldata "edit" [.u32] [n + 3])
        expect "edit" edited (.returned .empty)
        d := post
        let low : U256 := 7 ||| (3 <<< 160)
        let high : U256 := 9 <<< 32
        expect "first" (d.world.sload d.address 8) (low ||| ((n + 1) <<< 224))
        expect "second" (d.world.sload d.address 9) (high ||| (n + 3))
        let tmp := fun i => d.world.transient.getD (d.address, i) 0
        expect "scratch first" (tmp 8) (low ||| ((n + 2) <<< 224))
        expect "scratch second" (tmp 9) (high ||| (n + 1))
        let saved : Anchored Duo := (Places.read d.state).saved
        let p : Duo := saved.c
        expect "decoded" (p.x, p.y) ((n + 1).setWidth 32, (n + 3).setWidth 32)
        let (_, out) ← call d 7 (calldata "y" [] [])
        expect "read" out (.returned (wordBytes [n + 3])) }

/-- A mapping closes its own word. The following two scalars can
still share a word across a product or record boundary. -/
abbrev Ledger := ((Address → U64) × U64) × U128

structure Account where
  entries : Address → U64
  count : U64
  deriving Storable

-- A whole field after a mapping keeps the entire function intact.
open Omegyu.Std.Packing.Generic in
example {c : Context} {r : Ref Ty.denote (Shape.of Account)} {p : Place (Shape.of Account)}
    (resolved : r.eval c = .ok p) :
    Binding.scalar .u64 id c (Storable.store Account r).count (fun s => (s.as Account p).count)
      (fun s u => State.Kept p s u ∧ (u.as Account p).entries = (s.as Account p).entries) := by
  let path : Location (Shape.of Account) (.value .u64) := Location.root.right
  have law := Implements.whole (Binding.leaf_satisfies .u64 id) rfl
  have field := Account.Groups.projections.access Prod.fst Prod.fst (law.inside path)
  apply field resolved
  intro s u kept
  have same := kept.view p.fst (fun h => Place.not_within_fst_snd h)
  exact ⟨kept.lift (path.within p), congrArg (Storable.ofShape (α := Address → U64)) same⟩

structure Summary where
  account : Account
  total : U128
  deriving Storable

structure Small where
  account : Account
  flags : BitVec 31
  deriving Storable

example : (Shape.of Small).span = 2 := rfl
example : Action.On Small [U64] Unit := fun p n => do
  p.account.entries[caller] ≔ n
  p.account.count ≔ n
  p.flags ≔ 7

example : (Shape.of ((U64 × U64) × U128)).span = 1 := rfl
example : (Shape.of ((U128 × U64) × U128)).span = 2 := rfl
example : (Shape.of Ledger).span = 2 := rfl
example : (Shape.of Summary).span = 2 := rfl
example : (Shape.of (U128 × (U64 × (Address → U64)))).span = 2 := rfl
example : (Shape.of (U64 × ((Array U64 × U32) × U64))).span = 3 := rfl
example : (Shape.of ((U64 × Array U64) × U64)).span = 3 := rfl
example : (Shape.of (U64 × (U64 × Array U64))).span = 2 := rfl

structure Accounts where
  saved : AtSlot 16 Ledger
  scratch : AtSlot 16 Summary .transient
  deriving Storage

set_option maxRecDepth 2048 in
def accounts : Contract := (Module.ofMethods [
  .procedure "put" [U64, U128] fun n t => do
    let p := Accounts.store.saved
    p.fst.fst[caller] ≔ n
    p.fst.snd ≔ n + 1
    p.snd ≔ t
    let r := Accounts.store.scratch
    r.account.entries[caller] ≔ n + 2
    r.total ≔ t + 1
    r.account.count ≔ n,
  .procedure "edit" [U64] fun n => do
    Accounts.store.saved.fst.snd ≔ n,
  .view "count" [] U64 Accounts.store.saved.fst.snd.load
]).deployed "Accounts"

def accountScenario : Test :=
  { name := "packing: share both sides of a nested record boundary after a mapping"
    check := do
      let mut d ← deploy accounts 1 100
      let key := (bytesWords (Keccak.hash (wordBytes [7, 16])) 0 1).headD 0
      for n in ([11, 19] : List U256) do
        let t := (1 <<< 120) + n
        let (next, written) ← call d 7 (calldata "put" [.u64, .u128] [n, t])
        expect "set" written (.returned .empty)
        let (post, edited) ← call next 7 (calldata "edit" [.u64] [n + 5])
        expect "edit" edited (.returned .empty)
        d := post
        let saved := d.world.sload d.address
        let tmp := fun i => d.world.transient.getD (d.address, i) 0
        expect "persistent words" (saved 16, saved 17, saved 18) (0, (n + 5) ||| (t <<< 64), 0)
        expect "transient words" (tmp 16, tmp 17, tmp 18) (0, n ||| ((t + 1) <<< 64), 0)
        expect "mapping" (saved key, tmp key) (n, n + 2)
        let p : Ledger := (Accounts.read d.state).saved
        let r : Summary := (Accounts.read d.state).scratch
        expect "decoded pair" (p.1.1 7, p.1.2, p.2)
          (n.setWidth 64, (n + 5).setWidth 64, t.setWidth 128)
        expect "decoded record" (r.account.entries 7, r.account.count, r.total)
          ((n + 2).setWidth 64, n.setWidth 64, (t + 1).setWidth 128)
        let (_, out) ← call d 7 (calldata "count" [] [])
        expect "read" out (.returned (wordBytes [n + 5])) }

/-- The ABI uses ordinary integers. The checked conversions to the
two storage widths happen in the handler. -/
structure Flags where
  current : AtSlot 6 (BitVec 31 × BitVec 225)
  scratch : AtSlot 6 (Array (BitVec 31)) .transient
  deriving Storage

def flags : Contract := (Module.ofMethods [
  .procedure "put" [U32, U256] fun x y => do
    Flags.store.current.snd ≔ y.narrow
    Flags.store.current.fst ≔ x.narrow
    Flags.store.scratch.push x.narrow,
  .view "low" [] U32 do return (← Flags.store.current.fst.load).resize
]).deployed "Flags"

def flagScenario : Test :=
  { name := "packing: nonstandard widths in a product and a transient array"
    check := do
      let mut d ← deploy flags 1 100
      let key := (bytesWords (Keccak.hash (wordBytes [6])) 0 1).headD 0
      let mut data : U256 := 0
      for i in [:9] do
        let x : U256 := (1 <<< 31) - 1 - BitVec.ofNat 256 i
        let y : U256 := (1 <<< 225) - 1 - BitVec.ofNat 256 i
        let (post, out) ← call d 7 (calldata "put" [.u32, .u256] [x, y])
        expect "put" out (.returned .empty)
        d := post
        expect "pair" (d.world.sload d.address 6) (x ||| (y <<< 31))
        expect "next word" (d.world.sload d.address 7) 0
        if i % 8 = 0 then data := 0
        data := data ||| (x <<< (31 * (i % 8)))
        let cell := key + BitVec.ofNat 256 (i / 8)
        expect "array" (d.world.transient.getD (d.address, cell) 0) data
        let (_, low) ← call d 7 (calldata "low" [] [])
        expect "read" low (.returned (wordBytes [x]))
      let before := d.world.sload d.address 6
      for input in ([[1 <<< 31, 0], [0, 1 <<< 225]] : List (List U256)) do
        let (post, out) ← call d 7 (calldata "put" [.u32, .u256] input)
        expect "overflow" out (.reverted (Failure.panic 0x11).data)
        expect "rollback" (post.world.sload d.address 6) before }

/-- Later reservations can separate a mapping from its counter.
After the reserved slot the counter and two neighbors still fit one word. -/
structure ReservedAccount where
  account : Account
  total : U128
  marker : AtSlot 1 U128
  epoch : AtBit 576 U64
  deriving Storable

structure ReservedPair (α : Type) where
  account : α
  total : U128
  marker : AtSlot 1 U128
  epoch : AtBit 576 U64
  deriving Storable

abbrev Entry := (Address → U64) × U64
example : (Shape.of ReservedAccount).span = 3 := rfl
example : (Shape.of (ReservedPair Entry)).span = 3 := rfl
example : (Shape.of (ReservedPair Account)).span = 3 := rfl

structure SharedHead (α : Type) where
  marker : AtSlot 0 Bool
  count : U128
  payload : α
  deriving Storable

structure SharedEnds (α : Type) where
  low : U128
  payload : α
  high : U128
  marker : AtBit 8 U64
  deriving Storable

example : (Shape.of (SharedHead (U64 × Array U64))).span = 3 := rfl
example : (Shape.of (SharedEnds (U64 × Array U64 × U64))).span = 4 := rfl

structure ReservedWorld where
  saved : AtSlot 12 ReservedAccount
  scratch : AtSlot 12 (ReservedPair Entry) .transient
  deriving Storage

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
def reserved : Contract := (Module.ofMethods [
  .procedure "write" [U64, U128] fun n t => do
    let a := ReservedWorld.store.saved
    a.account.entries[caller] ≔ n
    a.account.count ≔ n + 1
    a.epoch ≔ n + 2
    a.total ≔ t
    a.marker ≔ t + 1
    let b := ReservedWorld.store.scratch
    b.account.fst[caller] ≔ n + 3
    b.total ≔ t + 2
    b.epoch ≔ n + 4
    b.account.snd ≔ n + 5
    b.marker ≔ t + 3,
  .procedure "edit" [U64] fun n => do
    ReservedWorld.store.saved.account.count ≔ n
    ReservedWorld.store.scratch.epoch ≔ n + 1,
  .view "count" [] U64 ReservedWorld.store.saved.account.count.load
]).deployed "ReservedWorld"

def reservedScenario : Test :=
  { name := "packing: place automatic components around later slot and bit reservations"
    check := do
      let mut d ← deploy reserved 1 101
      let key := U256.ofBytes (Keccak.hash (wordBytes [7, 12]))
      for n in ([10, 30] : List U256) do
        let t := (1 <<< 126) + n
        let (post, out) ← call d 7 (calldata "write" [.u64, .u128] [n, t])
        expect "write" out (.returned .empty)
        let (edited, result) ← call post 7 (calldata "edit" [.u64] [n + 6])
        expect "edit" result (.returned .empty)
        d := edited
        let saved := d.world.sload d.address
        let tmp := fun i => d.world.transient.getD (d.address, i) 0
        expect "mapping" (saved key, tmp key) (n, n + 3)
        expect "marker" (saved 13, tmp 13) (t + 1, t + 3)
        expect "counter edit" (saved 14) ((n + 6) ||| ((n + 2) <<< 64) ||| (t <<< 128))
        expect "epoch edit" (tmp 14) ((n + 5) ||| ((n + 7) <<< 64) ||| ((t + 2) <<< 128))
        expect "next slot" (saved 15, tmp 15) (0, 0)
        let a : ReservedAccount := (ReservedWorld.read d.state).saved
        let b : ReservedPair Entry := (ReservedWorld.read d.state).scratch
        expect (α := U64 × U64 × U64 × U128) "record" (a.account.entries 7, a.account.count, a.epoch, a.total)
          (n.setWidth 64, (n + 6).setWidth 64, (n + 2).setWidth 64, t.setWidth 128)
        expect (α := U64 × U64 × U64 × U128) "pair" (b.account.1 7, b.account.2, b.epoch, b.total)
          ((n + 3).setWidth 64, (n + 5).setWidth 64, (n + 7).setWidth 64, (t + 2).setWidth 128)
        let (_, count) ← call d 7 (calldata "count" [] [])
        expect "count" count (.returned (wordBytes [n + 6])) }

end Tests.Packing.Records
