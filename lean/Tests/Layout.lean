import Examples.Access.ManagedToken
import Omegyu.Check
import Omegyu.Logic.Layout
import Tests.Stored
import Tests.Token

/-!
# Layouts

A layout that overlaps, or that places a root twice, is not a value: the
first part has Lean reject three of them and accept their repairs.  The
second part checks that compiled code keeps a word of storage at the slot
`Slot.of` says, with Keccak-256 as the hash, which is what
`Layout.slot_injective` is about: of a value, of a word inside one, a byte
string's or an array's, and under a key of any type.
-/

namespace Tests.Layout

open Omegyu Omegyu.Check Omegyu.Dsl

def count : FieldDecl := ⟨"count", .persistent, .value .u256⟩
def pair : FieldDecl := ⟨"pair", .persistent, .value (.tuple [.u256, .u256])⟩
def book : FieldDecl := ⟨"book", .persistent, .map .address (.value .u256)⟩
def lock : FieldDecl := ⟨"lock", .transient, .value .bool⟩

/-- A value of two words from slot 0, then a root at slot 1, inside it. -/
example : True := by
  fail_if_success
    have : Layout := { placed := [⟨pair, 0⟩, ⟨count, 1⟩] }
  trivial

/-- The same roots apart. -/
example : Layout := { placed := [⟨pair, 0⟩, ⟨count, 2⟩] }

/-- A slot of persistent storage and the same slot of transient storage do
not overlap. -/
example : Layout := { placed := [⟨count, 0⟩, ⟨lock, 0⟩] }

/-- A root placed twice, at slots that are apart. -/
example : True := by
  fail_if_success
    have : Layout := { placed := [⟨count, 0⟩, ⟨count, 1⟩] }
  trivial

/-- A root declared twice has no automatic layout. -/
example : True := by
  fail_if_success
    have : Layout := .sequential [count, book, count]
  trivial

/-- The sequential layout numbers each region from 0. -/
example : (Layout.sequential [pair, lock, book, count]).placed
    = [⟨pair, 0⟩, ⟨lock, 0⟩, ⟨book, 2⟩, ⟨count, 3⟩] := rfl

/-- Two layouts that share a slot do not go side by side. -/
example : True := by
  fail_if_success
    have : Layout := (Layout.sequential [pair]).append (.sequential [count])
  trivial

/-- One placed after the other always fits. -/
example : ((Layout.sequential [pair, lock]).after (.sequential [count, book])).placed
    = [⟨pair, 0⟩, ⟨lock, 0⟩, ⟨count, 2⟩, ⟨book, 3⟩] := rfl

/-- A layout moved up, as for a part kept away from the first slots. -/
example : ((Layout.sequential [count, book]).shift 100 0).placed
    = [⟨count, 100⟩, ⟨book, 101⟩] := rfl

/-- The final EVM slot fits exactly, including at an explicit transient base. -/
example : Layout := .sequential [count, lock] (persistent := 2 ^ 256 - 1)
  (transient := 2 ^ 256 - 1)

/-- Neither a converted base nor the end of a root may wrap. -/
example : True := by
  fail_if_success
    have : Layout := { placed := [⟨count, 0⟩, ⟨book, 2 ^ 256⟩] }
  fail_if_success
    have : Layout := { placed := [⟨pair, 2 ^ 256 - 1⟩] }
  fail_if_success
    have : Layout := (Layout.sequential [lock]).shift 0 (2 ^ 256)
  fail_if_success
    have : Layout := (Layout.sequential [count] (persistent := 2 ^ 256 - 1)).after
      (.sequential [pair])
  trivial

example : Layout.checked [⟨pair, 12⟩, ⟨count, 13⟩] = none := by decide
example : (Layout.checked [⟨pair, 12⟩, ⟨lock, 13⟩]).isSome := by decide

/-- A zero-word field occupies no part of the surrounding interval. -/
example : Layout := { placed := [⟨pair, 0⟩, ⟨⟨"empty", .persistent, .value (.tuple [])⟩, 1⟩] }

/-- Hashing a namespace does not exempt its slots from overlap checks. -/
example : True := by
  fail_if_success
    have : Layout := { placed := [⟨pair, Layout.namespaceSlot "app"⟩,
      ⟨book, Layout.namespaceSlot "app" + 1⟩] }
  trivial

/-! ## Independent components -/

structure Small where
  count : U256
  deriving Storable

structure Larger where
  count : U256
  more : U256
  deriving Storable

private def a := (Root.named Small "openzeppelin.storage.ERC20").decl
private def b := (Root.named Small "openzeppelin.storage.Ownable").decl
private def t := (Root.named Small "openzeppelin.storage.Ownable" .transient).decl
private def c := (Root.named Larger "openzeppelin.storage.ERC20").decl

example : StoreOf Small := Store.named "openzeppelin.storage.Ownable" .transient

/-- Reference vectors from cast index-erc7201. -/
def namespaces : Test :=
  { name := "layout: component growth and reordering preserve both regions"
    check := do
      let before := (Layout.For.namespaced [a, b]).layout
      let after := (Layout.For.namespaced [t, b, c]).layout
      let xs : Option Nat := some 0x52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace00
      let ys : Option Nat := some 0x9016d09d72d40fdae2fd8ceac6b6234c7706214fd39c1cd1e609a0528c199300
      expect "first" (before.base? a) xs
      expect "second" (before.base? b) ys
      expect "grown" (after.base? c) xs
      expect "unchanged neighbor" (after.base? b) ys
      expect "transient" (after.base? t) ys }

/-! ## The slots of compiled code -/

/-- Keccak-256 of words, as a mapping hashes a key and a slot and a list
its slot. -/
def keccakWords (ws : List U256) : U256 :=
  (bytesWords (Keccak.hash (wordBytes ws)) 0 1).headD 0

/-- The word the machine keeps at the first slot of a place of storage,
named in code with constant keys, or of a way into the value there; a
list's is its count, a sum's its tag. -/
def kept (d : Deployed) (layout : Layout) (r : Ref Ty.denote shape) (offset : Nat := 0)
    (inside : List Step := []) : Except String U256 := do
  let .ok path := r.path.eval default | throw s!"a key on the way to {r.name} fails"
  match layout.placed.find? (·.decl = ⟨r.name, r.region, r.top⟩) with
  | none => throw s!"the layout does not place {r.name}"
  | some p => return d.world.sload d.address (p.slot keccakWords (path ++ inside) offset)

/-- An address as a constant key. -/
def holder (a : Address) : Expr Ty.denote .address := .const a

open Tests.Token in
def tokenSlots : Test :=
  { name := "layout: the token's compiled code keeps balances at the slots of its layout"
    check := do
      let d ← deployed
      let (d, _) ← call d alice (transfer 0xb0b 300)
      let layout := Omegyu.Std.Token.contract.layout
      let state := Omegyu.Std.Token.state
      expect "raw ERC-7201 slot" (d.world.sload d.address
        0x3c5a5078a2965214157c67e51211db6e4f47b8002ce51d1835d445685a89ab00) (word 1000)
      expect "the supply's slot" (← kept d layout state.totalSupply) (word 1000)
      expect "the sender's slot" (← kept d layout state.balances[holder 0xa11ce]) (word 700)
      expect "the recipient's slot" (← kept d layout state.balances[holder 0xb0b]) (word 300)
      expect "another holder's slot" (← kept d layout state.balances[holder 0xca401]) (word 0) }

namespace ByHand

open Omegyu.Std

/-- The managed token's parts but the token, at a root of their own. -/
structure Rest where
  ownership : Ownable.State
  /-- Pausable accepts a standalone reference after the two ownership slots. -/
  paused : AtSlot 2 Bool
  deriving Storable

/-- The token's storage, at the root of a whole `ERC20.State`. -/
def token : StoreOf ERC20.State := Store.root _

def rest : StoreOf Rest := Store.root _

def module : Module .unit :=
  ERC20.module token {
    hooks := { beforeTransfer := fun _ _ _ => Pausable.whenNotPaused rest.paused }
    metadata := some ⟨"Managed Token", "MGT", 18⟩
    mint := some (.owner rest.ownership) }
    ++ Ownable.module rest.ownership ++ Pausable.module rest.paused (Ownable.onlyOwner rest.ownership)

/-- The managed token with its parts at two roots placed by hand: the
token's from slot 10 and the rest after it. -/
def contract : Contract :=
  let layout := (Layout.sequential [(Root.of ERC20.State).decl]).shift 10 0
  let init : Action [Address, U256] Unit := fun admin supply => do
    Ownable.init rest.ownership admin
    ERC20.mint token admin supply
  module.deployed "ManagedToken" init
    (layout := .use (layout.after (.sequential [(Root.of Rest).decl])))

end ByHand

open Tests.Token in
def explicitSlots : Test :=
  { name := "layout: a layout chosen by hand is the one compiled code uses"
    check := do
      let d ← deploy ByHand.contract alice token (wordBytes [word 0xa11ce, word 1000])
      let (d, r) ← call d alice (transfer 0xb0b 300)
      expect "a transfer" r (returned [word 1])
      let layout := ByHand.contract.layout
      expect "where the token is placed" (layout.base? (Root.of Std.ERC20.State).decl) (some 10)
      expect "the supply's slot" (← kept d layout ByHand.token.totalSupply) (word 1000)
      expect "the recipient's slot"
        (← kept d layout ByHand.token.balances[holder 0xb0b]) (word 300)
      expect "the owner's slot" (← kept d layout ByHand.rest.ownership.owner) (word 0xa11ce)
      expect "slot 0, which nothing is placed at" (d.world.sload d.address 0) (word 0) }

/-- The call data of a call to a method. -/
def calling (m : Method .unit) (args : Values m.params) : ByteArray :=
  calldata m.sig.name m.params (Values.encode m.params args)

/-- What Solidity keeps at the slot of a byte string of more than 31 bytes:
twice its length and one. -/
def longLength (bytes : List UInt8) : U256 := BitVec.ofNat 256 (2 * bytes.length + 1)

/-- The word of a value's words (`Ty.encode`) at an index. -/
def wordOf (τ : Ty) (v : τ.denote) (i : Nat) : U256 := (τ.encode v).getD i 0

open Tests.Token (alice word) in
open Tests.Abi (utf8) in
open Tests.Stored in
def valueSlots : Test :=
  { name := "layout: compiled code keeps the words in values and under keys at their traces"
    check := do
      let name := utf8 long
      let d ← deploy Stored.contract alice 0x5d
      let (d, _) ← call d alice
        (calling Method.setProfile (profile long [1, 2, 3] ["x", long] 7, ()))
      let (d, _) ← call d alice (calling Method.setGrid ([[1, 2, 3], [], [4]], ()))
      let (d, _) ← call d alice (calling Method.putName (name, 2, ()))
      let (d, _) ← call d alice (calling Method.putList ([1, 2], 5, ()))
      let layout := Stored.contract.layout
      let here offset inside := kept d layout state.profile.side offset inside
      expect "a long name's length" (← here 0 []) (longLength name)
      expect "its second word" (← here 0 [.fst, .item 1]) (wordOf .string name 2)
      expect "the scores' count" (← here 1 []) (word 3)
      expect "the last score" (← here 0 [.snd, .fst, .item 2]) (word 3)
      expect "a short tag, kept in its slot" (← here 0 [.snd, .snd, .fst, .item 0])
        (word (0x78 * 2 ^ 248 + 2))
      expect "a long tag's length" (← here 0 [.snd, .snd, .fst, .item 1]) (longLength name)
      expect "its first word" (← here 0 [.snd, .snd, .fst, .item 1, .item 0])
        (wordOf .string name 1)
      expect "the level, after them" (← kept d layout state.profile.bits.ref) (word 7)
      let grid offset inside := kept d layout state.grid offset inside
      expect "the grid's rows" (← grid 0 []) (word 3)
      expect "an empty row's count" (← grid 0 [.item 1]) (word 0)
      expect "the last row's count" (← grid 0 [.item 2]) (word 1)
      expect "a word of the first row" (← grid 0 [.item 0, .item 2]) (word 3)
      expect "a word of the last row" (← grid 0 [.item 2, .item 0]) (word 4)
      let key : Expr Ty.denote .string := .const name
      let byList (xs : List U256) :=
        kept d layout state.byList[(.const xs : Expr Ty.denote (.array .u256))]
      expect "under a long name" (← kept d layout state.byName[key]) (word 2)
      expect "under a list" (← byList [1, 2]) (word 5)
      expect "under a shorter list" (← byList [1]) (word 0) }

def tests : List Test := [namespaces, tokenSlots, explicitSlots, valueSlots]

end Tests.Layout
