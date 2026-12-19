import Omegyu.Std.Data.List
import Tests.Abi
import Tests.Layout

/-!
# Structures in storage, compiled

A contract whose storage nests every shape: a mapping to a product holding
a balance, a list of strings and a mapping; a list of lists; a list of
mappings; a sum of a number, a pair and a list; and a list in transient
storage.  It runs as compiled code and as its meaning call by call, with
the answers written out by hand: values written through each structure, the
panics of an index from the count on, of a list taken from when empty and
of a sum whose tag no alternative has, the neighbours of each structure
written left as they were, an alternative of the sum holding what it last
held, and the transient list gone in the next transaction.  The words the
compiled code keeps are read back at the slots `Placed.slot` gives with
Keccak-256 as the hash.
-/

namespace Tests.Storage

open Omegyu Omegyu.Dsl Omegyu.Check
open Tests.Abi (request reply counted)
open Tests.Token (alice bob carol word)

/-- A holder's position: a balance, notes, and the spenders it approves. -/
structure Position where
  balance : U256
  notes : List String
  approved : Address → Bool
  deriving Storable

/-- A number, an address with an amount, or a list of numbers. -/
inductive Choice where
  | number (n : U256)
  | pair (who : Address) (amount : U256)
  | list (xs : List U256)
  deriving Storable

/-- What the contract keeps. -/
structure State where
  total : U256
  positions : Address → Position
  grid : List (List U256)
  ledgers : List (Address → U256)
  choice : Choice
  deriving Storable

/-- What the contract keeps for one transaction. -/
structure Scratch where
  numbers : List U256
  pushes : U256
  deriving Storable

def state : StoreOf State := Store.root _

def scratch : StoreOf Scratch := Store.root _ .transient

namespace Method

def deposit : Method .unit := .procedure "deposit" [.address, .u256] fun who amount => do
  state.positions[who].balance += amount
  state.total += amount

def balanceOf : Method .unit := .view "balanceOf" [.address] .u256 fun who =>
  state.positions[who].balance.load

def totalOf : Method .unit := .view "total" [] .u256 state.total.load

def note : Method .unit := .procedure "note" [.address, .string] fun who text =>
  state.positions[who].notes.push text

def noteAt : Method .unit := .view "noteAt" [.address, .u256] .string fun who i =>
  state.positions[who].notes.getAt i

def noteCount : Method .unit := .view "noteCount" [.address] .u256 fun who =>
  state.positions[who].notes.length

def approve : Method .unit := .procedure "approve" [.address, .address] fun who spender => do
  state.positions[who].approved[spender] ≔ true

def isApproved : Method .unit := .view "isApproved" [.address, .address] .bool fun who spender =>
  state.positions[who].approved[spender].load

def addRow : Method .unit := .procedure "addRow" [] do
  let _ ← state.grid.grow
  pure ()

def put : Method .unit := .procedure "put" [.u256, .u256] fun row x => do
  (← state.grid.at row).push x

def cell : Method .unit := .view "cell" [.u256, .u256] .u256 fun row col => do
  (← state.grid.at row).getAt col

def rowLength : Method .unit := .view "rowLength" [.u256] .u256 fun row => do
  (← state.grid.at row).length

def dropRow : Method .unit := .procedure "dropRow" [] state.grid.shrink

def openLedger : Method .unit := .procedure "openLedger" [] do
  let _ ← state.ledgers.grow
  pure ()

def credit : Method .unit := .procedure "credit" [.u256, .address, .u256] fun i who amount => do
  (← state.ledgers.at i)[who] += amount

def ledger : Method .unit := .view "ledger" [.u256, .address] .u256 fun i who => do
  (← state.ledgers.at i)[who].load

def pickNumber : Method .unit := .procedure "pickNumber" [.u256] fun x => do
  (← state.choice.select Choice.number.alt) ≔ x

def pickPair : Method .unit := .procedure "pickPair" [.address, .u256] fun a x => do
  let pair := (← state.choice.select Choice.pair.alt).as Choice.pair.Payload
  pair.who ≔ a
  pair.amount ≔ x

def pickList : Method .unit := .procedure "pickList" [.u256] fun x => do
  (← state.choice.select Choice.list.alt).push x

def useNumber : Method .unit := .procedure "useNumber" [] do
  let _ ← state.choice.select Choice.number.alt
  pure ()

def usePair : Method .unit := .procedure "usePair" [] do
  let _ ← state.choice.select Choice.pair.alt
  pure ()

/-- Writes the tag itself, as no alternative's selection does. -/
def setTag : Method .unit := .procedure "setTag" [.u256] fun t => do
  state.choice.tag ≔ t

def chosen : Method .unit := .view "chosen" [] .u256 <|
  state.choice.cases
    (fun n => n.load, fun p => (p.as Choice.pair.Payload).amount.load, fun l => l.length, ())

/-- Pushes two numbers to the transient list, counts the pushes and names
the sum of all the list holds. -/
def scratchSum : Method .unit := .returning "scratchSum" [.u256, .u256] .u256 fun a b => do
  scratch.numbers.push a
  scratch.numbers.push b
  scratch.pushes += 2
  scratch.numbers.fold 0 fun x acc => do return acc + (← x.load)

def scratchLength : Method .unit := .view "scratchLength" [] .u256 scratch.numbers.length

def scratchPushes : Method .unit := .view "scratchPushes" [] .u256 scratch.pushes.load

end Method

open Method in
def nested : Contract :=
  (Module.ofMethods
      [deposit, balanceOf, totalOf, note, noteAt, noteCount, approve, isApproved, addRow,
        put, cell, rowLength, dropRow, openLedger, credit, ledger, pickNumber, pickPair,
        pickList, useNumber, usePair, setTag, chosen, scratchSum, scratchLength,
        scratchPushes]).deployed
    "Nested"

def outOfRange : Ended := .reverted (Failure.panic 0x32).data
def empty : Ended := .reverted (Failure.panic 0x31).data
def noAlternative : Ended := .reverted (Failure.panic invalidTag).data
def done : Ended := reply .unit ()

/-- Calls the contract on both sides, in order, and fails unless each call
ended as expected. -/
def steps (d : Deployed) : List (String × ByteArray × Ended) → Except String Deployed
  | [] => pure d
  | (what, data, expected) :: rest => do
    let (d, ended) ← call d alice data
    expect what ended expected
    steps d rest

def positionsKept : Test :=
  { name := "storage: a mapping to a product of a value, a list and a mapping"
    check := do
      let long := counted 40 65
      let d ← steps (← deploy nested alice 0x7076)
        [ ("deposit(alice, 5)", request "deposit" [.address, .u256] (alice, 5, ()), done),
          ("deposit(alice, 2)", request "deposit" [.address, .u256] (alice, 2, ()), done),
          ("alice's balance", request "balanceOf" [.address] (alice, ()), reply .u256 7),
          ("bob's balance beside it", request "balanceOf" [.address] (bob, ()), reply .u256 0),
          ("the total, another root", request "total" [] (), reply .u256 7),
          ("a note", request "note" [.address, .string] (alice, counted 3 97, ()), done),
          ("a long note", request "note" [.address, .string] (alice, long, ()), done),
          ("the notes", request "noteCount" [.address] (alice, ()), reply .u256 2),
          ("the long note", request "noteAt" [.address, .u256] (alice, 1, ()),
            reply .string long),
          ("a note from the count on", request "noteAt" [.address, .u256] (alice, 2, ()),
            outOfRange),
          ("bob's notes", request "noteCount" [.address] (bob, ()), reply .u256 0),
          ("the balance beside the notes", request "balanceOf" [.address] (alice, ()),
            reply .u256 7),
          ("approve(alice, carol)", request "approve" [.address, .address] (alice, carol, ()),
            done),
          ("carol approved", request "isApproved" [.address, .address] (alice, carol, ()),
            reply .bool true),
          ("bob not approved", request "isApproved" [.address, .address] (alice, bob, ()),
            reply .bool false),
          ("carol not approved by bob",
            request "isApproved" [.address, .address] (bob, carol, ()), reply .bool false),
          ("the notes beside the approvals", request "noteCount" [.address] (alice, ()),
            reply .u256 2) ]
      let layout := nested.layout
      let position := state.positions[Layout.holder alice]
      expect "alice's balance at its slot" (← Layout.kept d layout position.balance) (word 7)
      expect "alice's note count at its slot" (← Layout.kept d layout position.notes.toRef) (word 2)
      expect "alice's approval of carol at its slot"
        (← Layout.kept d layout position.approved[Layout.holder carol]) (word 1)
      expect "the total at its slot" (← Layout.kept d layout state.total) (word 7) }

def listsKept : Test :=
  { name := "storage: a list of lists and a list of mappings"
    check := do
      let d ← steps (← deploy nested alice 0x7077)
        [ ("dropRow of none", request "dropRow" [] (), empty),
          ("a cell of no row", request "cell" [.u256, .u256] (0, 0, ()), outOfRange),
          ("addRow", request "addRow" [] (), done),
          ("addRow", request "addRow" [] (), done),
          ("put(0, 4)", request "put" [.u256, .u256] (0, 4, ()), done),
          ("put(1, 5)", request "put" [.u256, .u256] (1, 5, ()), done),
          ("put(1, 6)", request "put" [.u256, .u256] (1, 6, ()), done),
          ("put(2, 1)", request "put" [.u256, .u256] (2, 1, ()), outOfRange),
          ("row 0 beside row 1", request "rowLength" [.u256] (0, ()), reply .u256 1),
          ("cell(0, 0)", request "cell" [.u256, .u256] (0, 0, ()), reply .u256 4),
          ("cell(1, 1)", request "cell" [.u256, .u256] (1, 1, ()), reply .u256 6),
          ("cell(1, 2)", request "cell" [.u256, .u256] (1, 2, ()), outOfRange),
          ("dropRow", request "dropRow" [] (), done),
          ("row 1 gone", request "rowLength" [.u256] (1, ()), outOfRange),
          ("addRow where row 1 was", request "addRow" [] (), done),
          ("the row holds what it last held", request "cell" [.u256, .u256] (1, 1, ()),
            reply .u256 6),
          ("a ledger of none", request "ledger" [.u256, .address] (0, alice, ()), outOfRange),
          ("openLedger", request "openLedger" [] (), done),
          ("openLedger", request "openLedger" [] (), done),
          ("credit(1, bob, 9)", request "credit" [.u256, .address, .u256] (1, bob, 9, ()),
            done),
          ("ledger 1 of bob", request "ledger" [.u256, .address] (1, bob, ()), reply .u256 9),
          ("ledger 0 of bob beside it", request "ledger" [.u256, .address] (0, bob, ()),
            reply .u256 0),
          ("credit(2, bob, 1)", request "credit" [.u256, .address, .u256] (2, bob, 1, ()),
            outOfRange),
          ("the grid beside the ledgers", request "cell" [.u256, .u256] (0, 0, ()),
            reply .u256 4) ]
      let layout := nested.layout
      expect "cell(1, 1) at its slot"
        (← Layout.kept d layout ((state.grid.item 1).item 1)) (word 6)
      expect "the rows at their slot" (← Layout.kept d layout state.grid.toRef) (word 2)
      expect "ledger 1 of bob at its slot"
        (← Layout.kept d layout (state.ledgers.item 1)[Layout.holder bob]) (word 9) }

def sumKept : Test :=
  { name := "storage: a sum switched, filled, read and switched back"
    check := do
      let d ← steps (← deploy nested alice 0x7078)
        [ ("the number at first", request "chosen" [] (), reply .u256 0),
          ("pickNumber(7)", request "pickNumber" [.u256] (7, ()), done),
          ("the number", request "chosen" [] (), reply .u256 7),
          ("pickPair(bob, 9)", request "pickPair" [.address, .u256] (bob, 9, ()), done),
          ("the pair's amount", request "chosen" [] (), reply .u256 9),
          ("useNumber", request "useNumber" [] (), done),
          ("the number as it was", request "chosen" [] (), reply .u256 7),
          ("pickList(4)", request "pickList" [.u256] (4, ()), done),
          ("pickList(5)", request "pickList" [.u256] (5, ()), done),
          ("the list's length", request "chosen" [] (), reply .u256 2),
          ("usePair", request "usePair" [] (), done),
          ("the pair as it was", request "chosen" [] (), reply .u256 9),
          ("setTag(3), no alternative's", request "setTag" [.u256] (3, ()), done),
          ("the sum with no alternative", request "chosen" [] (), noAlternative),
          ("setTag(2^255)", request "setTag" [.u256] (BitVec.ofNat 256 (2 ^ 255), ()), done),
          ("the sum with a huge tag", request "chosen" [] (), noAlternative),
          ("setTag(1)", request "setTag" [.u256] (1, ()), done),
          ("the pair once more", request "chosen" [] (), reply .u256 9),
          ("the total beside the sum", request "total" [] (), reply .u256 0) ]
      let layout := nested.layout
      let choice := state.choice
      expect "the tag at its slot" (← Layout.kept d layout choice) (word 1)
      expect "the number at its slot"
        (← Layout.kept d layout (choice.alt Choice.number.alt)) (word 7)
      expect "the pair's address at its slot"
        (← Layout.kept d layout (choice.alt Choice.pair.alt).fst) (word 0xb0b)
      expect "the pair's amount at its slot"
        (← Layout.kept d layout (choice.alt Choice.pair.alt).snd) (word 9)
      expect "the list's count at its slot"
        (← Layout.kept d layout (choice.alt Choice.list.alt)) (word 2)
      expect "the list's second number at its slot"
        (← Layout.kept d layout ((choice.alt Choice.list.alt).item 1)) (word 5) }

def transientKept : Test :=
  { name := "storage: a transient list holds within a transaction only"
    check := do
      let at_ : Address := 0x7079
      let net ← (Net.new).deploy nested alice at_ ()
      let (net, r) ← net.call alice at_ Method.scratchSum.sig (3, 4, ())
      expect "the sum within the first transaction" r (reply .u256 7)
      let (net, r) ← net.call alice at_ Method.scratchLength.sig ()
      expect "the list in the next" r (reply .u256 0)
      let (net, r) ← net.call alice at_ Method.scratchPushes.sig ()
      expect "the count beside it in the next" r (reply .u256 0)
      let (net, r) ← net.call alice at_ Method.scratchSum.sig (5, 6, ())
      expect "the sum within a third, of its own pushes only" r (reply .u256 11)
      let (_, r) ← net.call alice at_ Method.scratchLength.sig ()
      expect "the persistent state beside it" r (reply .u256 0) }

namespace StoredText

structure Buffers where
  payload : List UInt8
  deriving Storable

def saved : StoreOf Buffers := Store.root _
def scratch : StoreOf Buffers := Store.root _ .transient

/-- Stage a payload for another frame in this transaction. -/
def stage : Method .unit := .procedure "stage" [.bytes] fun bs => do scratch.payload ≔ bs

/-- A later frame copies the staged payload and clears the temporary slot. -/
def commit : Method .unit := .returning "commit" [] .bytes do
  saved.payload ≔ (← scratch.payload.load)
  scratch.payload ≔ .const []
  saved.payload.load

def contract : Contract :=
  (Module.ofMethods [stage, commit]).deployed "Buffers"

/-- Keep the same transaction's storage between frames. The persistent
value must survive clearing the transient slot at the same address. -/
def acrossFrames : Test :=
  { name := "storage: bytes in transient and persistent slots across frames"
    check := do
      let mut d ← Check.deploy contract alice 0x7111
      for n in [0, 1, 31, 32, 33, 64, 65, 3, 0] do
        let data := counted n 131
        let (d₁, _) ← Check.call d alice (request "stage" [.bytes] (data, ()))
        let (d₂, read) ← Check.call d₁ alice (request "commit" [] ())
        expect "committed payload" read (reply .bytes data)
        let (d₃, cleared) ← Check.call d₂ alice (request "commit" [] ())
        expect "cleared temporary slot" cleared (reply .bytes [])
        d := d₃ }

end StoredText

namespace StoredRows

abbrev Rows : Ty := .array (.tuple [.u256, .bool])

structure Table where
  rows : Val Rows
  deriving Storable

def saved : StoreOf Table := Store.root _
def scratch : StoreOf Table := Store.root _ .transient

/-- Stage pairs for a later frame. -/
def stage : Method .unit := .procedure "stage" [Rows] fun xs => do scratch.rows ≔ xs

/-- Consume and clear the staging area, then read the committed pairs. -/
def commit : Method .unit := .returning "commit" [] Rows do
  saved.rows ≔ (← scratch.rows.load)
  scratch.rows ≔ .const []
  saved.rows.load

def contract : Contract :=
  (Module.ofMethods [stage, commit]).deployed "Table"

def acrossFrames : Test :=
  { name := "storage: multiword array elements and a shorter replacement across frames"
    check := do
      let mut d ← Check.deploy contract alice 0x7112
      let inputs : List Rows.denote :=
        [[(7, true, ()), (8, false, ()), (9, true, ())], [(11, false, ())]]
      for xs in inputs do
        let (d₁, _) ← Check.call d alice (request "stage" [Rows] (xs, ()))
        let (d₂, read) ← Check.call d₁ alice (request "commit" [] ())
        expect "committed rows" read (reply Rows xs)
        d := d₂
      let (_, cleared) ← Check.call d alice (request "commit" [] ())
      expect "cleared rows" cleared (reply Rows []) }

end StoredRows

def tests : List Test :=
  [positionsKept, listsKept, sumKept, transientKept, StoredText.acrossFrames,
    StoredRows.acrossFrames]

end Tests.Storage
