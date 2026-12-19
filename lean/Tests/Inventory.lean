import Examples
import Omegyu.Compile.Abi
import Tests.Unit
import Tests.StorageLayout
import Tests.Vault.Unlocked

/-!
# What a contract's code names, and what it is given out as

A deployed module's layout places every root its code uses, so no use of
storage goes unplaced; what Lean still rejects is a layout chosen by hand
that leaves a used root out, two roots of one name with different shapes,
and an event a contract emits but does not declare.  The second part
checks the inventories of the examples in the kernel.  The third is the
ABI of the vault as the compiler writes it.
-/

namespace Tests.Inventory

open Omegyu Omegyu.Dsl Omegyu.Std Examples

/-- A counter, kept at a root of its own. -/
structure Counter where
  count : U256
  deriving Storable

/-- A book, kept at a root of its own. -/
structure Book where
  owed : Address → U256
  deriving Storable

/-- The counter's event. -/
inductive Event where
  | Counted (count : U256)
  deriving Events

def counter : StoreOf Counter := Store.root _

def book : StoreOf Book := Store.root _

/-- A root named as the counter's, with the shape of a book's. -/
def impostor : StoreOf Book := Storable.store Book { name := Named.name Counter : Root _ }.ref

/-- Reads the counter. -/
def reader : Method .unit := .view "read" [] .u256 counter.count.load

/-- Writes the book. -/
def writer : Method .unit := .procedure "write" [.address] fun holder => do book.owed[holder] ≔ 1

/-- Writes a book at the counter's root. -/
def clash : Method .unit := .procedure "clash" [.address] fun holder => do impostor.owed[holder] ≔ 1

/-- Emits the counter's event. -/
def announce : Method .unit := .procedure "announce" [] (Event.emit (.Counted 1))

/-- The layout places exactly the roots the code uses, in the order it
first uses them, the constructor first. -/
example :
    ((Module.ofMethods [reader, writer]).deployed "Placed"
        (show Constructor [U256] Unit from fun start => do counter.count ≔ start)).layout.decls
      = [(Root.of Counter).decl, (Root.of Book).decl] := by
  decide +kernel

-- A layout chosen by hand that leaves a used root out.
/--
error: The layout does not place `Tests.Inventory.Book`, which the code of this contract uses.
Add the root to the layout. A layout passed as `.extend layout` in place of `.use layout` has
the remaining roots placed for it.
-/
#guard_msgs in
example : Contract := (Module.ofMethods [reader, writer]).deployed "ByHand"
  (layout := .use { placed := [⟨(Root.of Counter).decl, 0⟩] })

-- Two roots of one name with different shapes.
/--
error: Two storage roots of this contract are named `Tests.Inventory.Counter` and hold
different data, so the code of one would read the other's. Give each root its own name.
-/
#guard_msgs in
example : Contract := (Module.ofMethods [reader, clash]).deployed "Clash"

/-- Left to inference, the events are those the code emits. -/
example : ((Module.ofMethods [announce]).deployed "Announces").events
    = [Event.Counted.decl] := by
  decide +kernel

/-- Pinned, an event the contract emits is one it declares: with the
counter's events declared it deploys, with none it does not. -/
example : Contract :=
  (Module.ofMethods [announce]).deployed "Announces" (declared := .of Event Empty)

/--
error: The code of this contract emits `Counted`, which is not among the events it declares.
Add the event to the declared ones, or leave `declared` out to declare what the code emits.
-/
#guard_msgs in
example : Contract :=
  (Module.ofMethods [announce]).deployed "Silent" (declared := .of Empty Empty)

/-- A policy whose code uses a root it does not declare. -/
example : True := by
  fail_if_success
    have : Contract :=
      Tests.Vault.unlocked.around { Lock.all with fields := [] }
  trivial

/-! ## The inventories of the examples -/

/-- The constructor reads decimals. The only runtime calls are asset transfers. -/
example : Vault.contract.calls = [.method IERC20Metadata.decimals.sig,
    .method IERC20.transferFrom.sig, .method IERC20.transfer.sig] := by
  decide +kernel

/-- The plain token calls nothing. -/
example : Token.contract.calls = [] := by decide +kernel

/-- The lock adds its error and its root to the vault's. -/
example : Lock.Error.Reentered.decl ∈ Vault.contract.errors ∧
    Vault.contract.errors.filter (· != Lock.Error.Reentered.decl) = Tests.Vault.unlocked.errors := by
  decide +kernel

example : Vault.contract.roots.filter (· ∉ Tests.Vault.unlocked.roots) = [Lock.default.decl] := by
  decide +kernel

/-- Every root the layout of an example places is one its code uses: no
slot is reserved for nothing. -/
example : ∀ root ∈ Vault.contract.layout.decls, root ∈ Vault.contract.roots := by decide +kernel

example : ∀ root ∈ ManagedToken.contract.layout.decls, root ∈ ManagedToken.contract.roots := by
  decide +kernel

/-! ## The ABI -/

/-- The installed routes are ERC-4626 (including ERC-20 and metadata)
and the explicit donation extension. -/
example : Vault.contract.methods.map Method.sig =
    IERC4626.schema.methods ++ Vault.IDonation.interface := rfl

/-! The receiver and a payable method are in the ABI. -/

def abiInventory : Test :=
  { name := "ABI: payable methods, receiver, events and errors"
    check := do
      let expected := json% [
        { type: "constructor", inputs: [], stateMutability: "nonpayable" },
        { type: "function", name: "balanceOf", inputs: [{ name: "account", type: "address" }],
          outputs: [{ name: "", type: "uint256" }], stateMutability: "view" },
        { type: "function", name: "totalSupply", inputs: [],
          outputs: [{ name: "", type: "uint256" }], stateMutability: "view" },
        { type: "function", name: "deposit", inputs: [],
          outputs: [], stateMutability: "payable" },
        { type: "function", name: "withdraw", inputs: [{ name: "amount", type: "uint256" }],
          outputs: [], stateMutability: "nonpayable" },
        { type: "receive", stateMutability: "payable" },
        { type: "event", name: "Deposit", inputs: [{ name: "owner", type: "address", indexed: true },
          { name: "amount", type: "uint256", indexed: false }], anonymous: false },
        { type: "event", name: "Withdrawal", inputs: [{ name: "owner", type: "address", indexed: true },
          { name: "amount", type: "uint256", indexed: false }], anonymous: false },
        { type: "error", name: "Reentered", inputs: [] },
        { type: "error", name: "TransferFailed", inputs: [] },
        { type: "error", name: "InsufficientBalance", inputs: [{ name: "held", type: "uint256" },
          { name: "needed", type: "uint256" }] }
      ]
      expect "wrapped ABI" (Compile.abi Wrapped.contract) expected }

/-- Wrapped ether sends ether and calls no method. -/
example : Wrapped.contract.pays = true ∧ Wrapped.contract.calls = [] := by decide +kernel

/-- The vault sends none. -/
example : Vault.contract.pays = false := by decide +kernel

def artifacts : Test :=
  { name := "artifact: every example compiles to an artifact"
    check := do
      for contract in [Token.contract, ManagedToken.contract, Vault.contract, Wrapped.contract] do
        match Compile.artifact contract with
        | .ok json =>
          let parsed ← Lean.Json.parse json.compress
          expect "artifact" parsed json
          expect "ABI" (← parsed.getObjVal? "abi") (Compile.abi contract)
        | .error message => throw s!"{contract.name}: {message}" }

def escapes : Test :=
  { name := "artifact: all JSON control characters, quotes, slashes and Unicode round-trip"
    check := do
      let name := String.ofList ((List.range 32).map Char.ofNat) ++ "\"\\λ🍃"
      let contract := (Module.ofMethods []).deployed name
      let json ← Compile.artifact contract
      let parsed ← Lean.Json.parse json.compress
      expect "name" (← parsed.getObjValAs? String "contractName") name
      expect "artifact" parsed json }

def tests : List Test := abiInventory :: escapes :: artifacts :: StorageLayout.tests

end Tests.Inventory
