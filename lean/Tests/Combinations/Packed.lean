import Tests.Combinations.Harness

/-! # Packed storage across calls, numeric conversions and rollback -/

namespace Tests.Combinations.Packed

open Omegyu Omegyu.Dsl Omegyu.Check

structure Point where
  lo : U64
  hi : U64
  deriving Storable

structure Book where
  rows : AtSlot 13 (Address → Array Point)
  stage : AtSlot 13 (Address → Array Point) .transient
  deriving Storage

structure IBook where
  record (xs : Array U64) : Call U64
  read (owner : Address) (i : U256) : View (U64 × U64)
  checkBatch (owner : Address) : View U64
  deriving Interface

def assign : Action.On Point [U64] Unit := fun dest x => do
  dest.lo ≔ x
  dest.hi ≔ x + 1

/-- Only the callback reads the staged batch. The method removes it before
returning so another batch in the same transaction starts empty. -/
def impl : IBook.Impl where
  record xs := do
    let stage := Book.store.stage[caller]
    let _ ← forRange xs.count (Expr.const (τ := .unit) ()) fun i _ => do
      assign (← Book.store.rows[caller].grow) xs[i]
      assign (← stage.grow) (xs[i] + 2)
      return .const ()
    let result ← (IBook.Handle.mk self).checkBatch caller
    let _ ← forRange xs.count (Expr.const (τ := .unit) ()) fun _ _ => do
      stage.shrink
      return .const ()
    return result
  read who i := do
    let p ← Book.store.rows[who].at i
    return (← p.lo.load, ← p.hi.load)
  checkBatch who := Book.store.stage[who].fold (0 : Expr _ .u64) fun p acc => do
    return acc + (← p.lo.load) + (← p.hi.load)

def book : Contract := impl.module.deployed "Book" (layout := .use Book.layout)

structure IImporter where
  twice (target : Address) (first second : Array U64) : Call U64
  deriving Interface

def importerImpl : IImporter.Impl where
  twice target first second := do
    let sink := IBook.Handle.mk target
    let a ← sink.record first
    let b ← sink.record second
    return a + b

def importer : Contract := importerImpl.module.deployed "Importer"

def batches : Test := both "packed mapping rows in the same slot in both regions" fun share => do
  let net ← Net.new.deploy book alice 151 () (share := share)
  let net ← net.deploy importer alice 152 () (share := share)
  let net ← step net 151 IBook.record.sig ([17], ()) (words [39]) (sender := bob)
  let net ← step net 152 IImporter.twice.sig (151, [1, 2, 3], [4, 5], ()) (words [55])
  let net ← step net 151 IBook.checkBatch.sig (152, ()) (words [0])
  let net ← step net 151 IBook.read.sig (bob, 0, ()) (words [17, 18])
  let head := U256.ofBytes (Keccak.hash (wordBytes [152, 13]))
  let base := U256.ofBytes (Keccak.hash (wordBytes [head]))
  expect "packed length" (net.world.sload 151 head) 5
  expect "two points in one word" (net.world.sload 151 base)
    (1 + (2 <<< 64) + (2 <<< 128) + (3 <<< 192))
  expect "partial last word" (net.world.sload 151 (base + 2)) (5 + (6 <<< 64))
  -- The first child succeeds. Overflow in the second must roll back both appends.
  let net ← step net 152 IImporter.twice.sig (151, [6], [7, -1], ()) (panic 0x11)
  let net ← step net 151 IBook.read.sig (152, 5, ()) (panic 0x32)
  for i in [0, 1, 2, 3, 4] do
    let _ ← step net 151 IBook.read.sig (152, i, ()) (words [i + 1, i + 2])

structure Delta where
  id : U64
  amount : I64
  tag : U128
  deriving Storable

structure Record where
  delta : AtSlot 6 Delta
  deriving Storage

structure ILimit where
  toInt64 (amount : I128) : View I64
  deriving Interface

def limitImpl : ILimit.Impl where
  toInt64 amount := pure amount.narrow

def limit : Contract := limitImpl.module.deployed "Limit"

structure IHistory where
  update (target : Address) (amount : I128) : Call I128
  read : View (U64 × I64 × U128)
  deriving Interface

/-- An external narrowing failure must roll back the increment in the low lane.
A negative amount fills only its own lane even though the ABI sign-extends it. -/
def historyImpl : IHistory.Impl where
  update target amount := do
    let entry := Record.store.delta
    entry.id += 1
    entry.tag ≔ 19
    entry.amount ≔ (← (ILimit.Handle.mk target).toInt64 amount)
    return (← entry.amount.load).resize
  read := do
    let entry := Record.store.delta
    return (← entry.id.load, ← entry.amount.load, ← entry.tag.load)

def history : Contract := historyImpl.module.deployed "History" (layout := .use Record.layout)

def signed : Test := both "signed static returns between packed unsigned neighbors" fun share => do
  let net ← Net.new.deploy limit alice 153 () (share := share)
  let net ← net.deploy history alice 154 () (share := share)
  let mut current := net
  for (i, amount) in [(1, -(2^63 : Int)), (2, -1), (3, 0), (4, 2^63 - 1)] do
    let expected := BitVec.ofInt 256 amount
    current ← step current 154 IHistory.update.sig (153, BitVec.ofInt 128 amount, ())
      (words [expected])
    let bits := BitVec.ofNat 256 (BitVec.ofInt 64 amount).toNat
    expect "only 64 bits hold the signed value" (current.world.sload 154 6)
      (i + (bits <<< 64) + (19 <<< 128))
    for outside in [-(2^63 : Int) - 1, 2^63] do
      current ← step current 154 IHistory.update.sig (153, BitVec.ofInt 128 outside, ())
        (panic 0x11)
      current ← step current 154 IHistory.read.sig () (words [i, expected, 19])

def tests : List Test := [batches, signed]

end Tests.Combinations.Packed
