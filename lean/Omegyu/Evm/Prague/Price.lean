import Omegyu.Evm.Prague.Format
import Omegyu.Evm.Gas.Schedule

/-!
# Prague data-dependent charges

This specification reads the byte, stack, transaction snapshot and
current state. Charges are gross before forwarding, so the full value
surcharge is present. The executable evaluator keeps the stipend and
the locally retained amount separate.
-/

namespace Omegyu.Evm.Prague

/-- PUSH, DUP and SWAP are fixed-price. All five LOG encodings
have the same data rate on top of their individual topic prices. -/
def category (b : Nat) : Nat :=
  if 0x5f ≤ b ∧ b ≤ 0x9f then 0
  else if 0xa0 ≤ b ∧ b ≤ 0xa4 then 0xa0
  else b

/-- The price relation is used only above the byte's minimum height.
Its arbitrary extension beyond the stack is immaterial there. -/
def word (xs : List U256) (i : Nat) : U256 := xs[i]?.getD 0

def destination (x : U256) : Address := BitVec.ofNat 160 (x.toNat % 2 ^ 160)

def empty (a : Account) : Prop := a.balance = 0 ∧ a.code.size = 0 ∧ a.nonce = 0

instance (a : Account) : Decidable (empty a) := by unfold empty; infer_instance

def access (j : Gas.Journal) (a : Address) : Nat := if a ∈ j.accounts then 100 else 2600

def rounded (length : U256) : Nat := (length.toNat + 31) / 32

def touched (b : Nat) (arg : Nat → U256) : Option Address :=
  match b with
  | 0x31 | 0x3b | 0x3c | 0x3f | 0xff => some (destination (arg 0))
  | 0xf1 | 0xf2 | 0xf4 | 0xfa => some (destination (arg 1))
  | _ => none

def delegated (b : Nat) (arg : Nat → U256) (w : World) : Option Address :=
  match b with
  | 0xf1 | 0xf2 | 0xf4 | 0xfa => delegationTarget (w.account (destination (arg 1))).code
  | _ => none

def lookupCost (w : World) (j : Gas.Journal) (a : Address) : Nat :=
  match delegationTarget (w.account a).code with
  | none => 0
  | some d => if d = a ∨ d ∈ j.accounts then 100 else 2600

def key (b : Nat) (self : Address) (arg : Nat → U256) : Option (Address × U256) :=
  match b with
  | 0x54 | 0x55 => some (self, arg 0)
  | _ => none

/-- EIP-2200 with EIP-2929's revised clean reset rate. -/
def write (o c v : U256) : Nat :=
  if c = v ∨ c ≠ o then 100 else if c = 0 then 20000 else 2900

/-- EIP-3529. A clear earns a credit, refilling removes that credit,
and restoration returns the difference from a warm read. -/
def credit (o c v : U256) : Int :=
  let cleared (x : U256) : Int := if o ≠ 0 ∧ x = 0 then 4800 else 0
  let restore := if c ≠ o ∧ v = o then (if o = 0 then 20000 else 2900) - (100 : Int) else 0
  cleared v - cleared c + restore

def original (w : World) (j : Gas.Journal) (a : Address) (k : U256) : U256 :=
  if a ∈ j.created then 0 else w.sload a k

def refund (b : Nat) (arg : Nat → U256) (w : World) (j : Gas.Journal) (f : Frame) : Int :=
  if b = 0x55 then
    credit (original w j f.msg.self (arg 0)) (f.world.sload f.msg.self (arg 0)) (arg 1)
  else 0

def charge (b floor : Nat) (arg : Nat → U256) (w : World) (j : Gas.Journal) (f : Frame) : Nat :=
  let a := destination (arg 0)
  let target := destination (arg 1)
  let cold := (f.msg.self, arg 0) ∉ j.slots
  match b with
  | 0x0a =>
    let exponent := (arg 1).toNat
    10 + 50 * (if exponent = 0 then 0 else (exponent.log2 + 8) / 8)
  | 0x20 => 30 + 6 * rounded (arg 1)
  | 0x31 | 0x3b | 0x3f => access j a
  | 0x37 | 0x39 | 0x3e | 0x5e => 3 * (1 + rounded (arg 2))
  | 0x3c => access j a + 3 * rounded (arg 3)
  | 0x54 => if cold then 2100 else 100
  | 0x55 =>
    let o := original w j f.msg.self (arg 0)
    let c := f.world.sload f.msg.self (arg 0)
    write o c (arg 1) + if cold then 2100 else 0
  | 0xa0 => floor + 8 * (arg 1).toNat
  | 0xf0 => 32000 + 2 * rounded (arg 2)
  | 0xf5 => 32000 + 2 * rounded (arg 2) + 6 * rounded (arg 2)
  | 0xf1 | 0xf2 =>
    access j target + lookupCost f.world j target + (if arg 2 = 0 then 0 else 9000) +
      (if b = 0xf1 ∧ arg 2 ≠ 0 ∧ empty (f.world.account target) then 25000 else 0)
  | 0xf4 | 0xfa => access j target + lookupCost f.world j target
  | 0xff =>
    5000 + (if a ∈ j.accounts then 0 else 2600) +
      (if empty (f.world.account a) ∧ (f.world.account f.msg.self).balance ≠ 0 then 25000 else 0)
  | _ => floor

end Omegyu.Evm.Prague
