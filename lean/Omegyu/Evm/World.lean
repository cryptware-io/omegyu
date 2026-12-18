import Std.Data.TreeMap
import Omegyu.Data.Word

/-!
# The world of the EVM

Accounts, their storage and transient storage, and the events emitted:
what a call can change, so that a revert restores all of it.  The
interpreter (`Omegyu/Evm/Machine.lean`) runs code on it; the machine of
intermediate code (`Omegyu/Ir/Semantics.lean`) holds it for what other
accounts keep. Ordered maps keep concrete lookups reducible by the
kernel, including transient keys with two components.
-/

namespace Omegyu.Evm

/-- Transient cells are ordered lexicographically. Equality of
positions means equality of both the storage address and the key. -/
abbrev cellOrder :=
  compareLex (compareOn (@Prod.fst Address U256)) (compareOn (@Prod.snd Address U256))

instance : Std.LawfulEqCmp cellOrder where
  eq_of_compare := by
    rintro ⟨a, k⟩ ⟨b, l⟩ h
    simp [cellOrder, compareLex, compareOn, Ordering.then_eq_eq] at h
    exact Prod.ext h.1 h.2

structure Account where
  /-- CREATE uses the creator's current nonce. An occupied nonce also
  prevents an address from being reused, even with empty code. -/
  nonce : BitVec 64 := 0
  code : ByteArray := .empty
  storage : Std.TreeMap U256 U256 := {}
  balance : U256 := 0
  deriving Inhabited

/-- An event a contract emitted. -/
structure Log where
  address : Address
  topics : List U256
  data : ByteArray
  deriving Inhabited

/-- Everything a call can change, so that a revert restores all of it. -/
structure World where
  accounts : Std.TreeMap Address Account := {}
  transient : Std.TreeMap (Address × U256) U256 cellOrder := {}
  logs : Array Log := #[]
  deriving Inhabited

/-- EIP-7702 recognises exactly the three-byte marker and one address. -/
def delegationTarget (code : ByteArray) : Option Address :=
  if code.size = 23 ∧ code.data[0]? = some 0xef ∧ code.data[1]? = some 1 ∧
      code.data[2]? = some 0 then
    some (Address.ofWord (U256.ofBytes (code.extract 3 23)))
  else none

def delegationCode (a : Address) : ByteArray :=
  if a = 0 then .empty else ⟨#[0xef, 1, 0]⟩ ++ a.toWord.toBytes.extract 12 32

namespace World

def account (w : World) (a : Address) : Account := w.accounts.getD a {}

/-- Resolution follows a single designator. EXTCODE instructions still
inspect the account's own code. A delegation to a precompile reads that
account's bytecode, without invoking its native implementation. -/
def executable (w : World) (a : Address) : ByteArray :=
  let code := (w.account a).code
  match delegationTarget code with
  | none => code
  | some target => (w.account target).code

theorem executable_eq {w : World} {a : Address} {image : ByteArray}
    (code : (w.account a).code = image) (ordinary : image.data[0]? ≠ some 0xef) :
    w.executable a = image := by
  simp [executable, code, delegationTarget, ordinary]

theorem executable_congr {w v : World} (same : ∀ a, (w.account a).code = (v.account a).code)
    (a : Address) : w.executable a = v.executable a := by
  simp only [executable, same]

def sload (w : World) (a : Address) (key : U256) : U256 :=
  (w.account a).storage.getD key 0

def sstore (w : World) (a : Address) (key value : U256) : World :=
  let acct := w.account a
  { w with accounts := w.accounts.insert a { acct with storage := acct.storage.insert key value } }

def tload (w : World) (a : Address) (key : U256) : U256 :=
  w.transient.getD (a, key) 0

def tstore (w : World) (a : Address) (key value : U256) : World :=
  { w with transient := w.transient.insert (a, key) value }

/-- Moves ether, or `none` when the sender holds less. -/
def transfer (w : World) (sender recipient : Address) (value : U256) : Option World :=
  let s := w.account sender
  if s.balance < value then none
  else
    let w := { w with accounts := w.accounts.insert sender { s with balance := s.balance - value } }
    let r := w.account recipient
    some { w with accounts := w.accounts.insert recipient { r with balance := r.balance + value } }

/-- Ether credited to an account, which then exists: the recipient's half
of `transfer`. -/
def credit (w : World) (a : Address) (amount : U256) : World :=
  let r := w.account a
  { w with accounts := w.accounts.insert a { r with balance := r.balance + amount } }

end World

end Omegyu.Evm
