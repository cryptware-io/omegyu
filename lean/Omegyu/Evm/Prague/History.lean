import Omegyu.Evm.Gas.Transaction

/-!
# Prague system calls and the EIP-2935 history contract

For a snapshot, give the block its parent-first history and use
`History.account` at `History.address`. For consecutive blocks, keep
the resulting world and run `History.recordParent` once before the first
transaction of each non-genesis block. Never refill a live contract from
the opcode's shorter history.
-/

namespace Omegyu.Evm.Prague

namespace SystemCall

def sender : Address := 0xfffffffffffffffffffffffffffffffffffffffe
abbrev gas : Nat := 30000000

/-- System operations get an independent grant, a fresh access journal
and no receipt. Absence and EVM failure are distinct from an unanswered
host request. The caller decides whether a missing result is permitted. -/
def run (oracle : Gas.Oracle .prague) (b : Block) (w : World) (addr : Address)
    (data : ByteArray) : Except Gas.Missing (Option (World × ByteArray)) := do
  let code := w.executable addr
  if code.isEmpty then return none
  let msg : Message := {
    self := addr, caller := sender, origin := sender, code, data, tx := { gasPrice := b.basefee } }
  let out ← Gas.execute oracle (g := gas) ⟨b, w, 0, msg, w, {}⟩
  let .returned output after journal := out.result | return none
  return some ({ accounts := journal.deletions.foldl (fun m a => m.erase a) after.accounts }, output)

end SystemCall

namespace History

def address : Address := 0x0000f90827f1c53a10cb7a02335b175320002935
abbrev window : Nat := 8191

/-- EIP-2935 runtime, excluding the nine bytes of deployment code.
https://eips.ethereum.org/EIPS/eip-2935#deployment -/
def runtime : ByteArray :=
  ⟨#[
    0x33, 0x73, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe, 0x14, 0x60, 0x46, 0x57, 0x60, 0x20,
    0x36, 0x03, 0x60, 0x42, 0x57, 0x5f, 0x35, 0x60, 0x01, 0x43, 0x03, 0x81, 0x11, 0x60,
    0x42, 0x57, 0x61, 0x1f, 0xff, 0x81, 0x43, 0x03, 0x11, 0x60, 0x42, 0x57, 0x61, 0x1f,
    0xff, 0x90, 0x06, 0x54, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd,
    0x5b, 0x5f, 0x35, 0x61, 0x1f, 0xff, 0x60, 0x01, 0x43, 0x03, 0x06, 0x55, 0x00]⟩

/-- The queried block must precede this one. Compare as naturals. -/
def inRange (b : Block) (height : U256) : Bool :=
  decide (height.toNat < b.number.toNat ∧ b.number.toNat ≤ height.toNat + window)

/-- The first write at activation records the parent of that block.
Before the ring fills, unwritten slots read zero. `none` denotes a
query outside the serving window of a deployed history contract. -/
def lookup (b : Block) (height : U256) (activation : Nat := 0) : Option U256 :=
  if inRange b height then
    some (if activation ≤ height.toNat + 1 then
      b.history[b.number.toNat - height.toNat - 1]?.getD 0 else 0)
  else none

def slot (height : Nat) : U256 := BitVec.ofNat 256 (height % window)

/-- Insert the newest hash last so it owns the slot. -/
def slots (n : Nat) (hashes : List U256) : Std.TreeMap U256 U256 :=
  match n, hashes with
  | n + 1, h :: tail => (slots n tail).insert (slot n) h
  | _, _ => {}

/-- Only use this when constructing an initial state. Existing chain
states already contain their own code and storage. -/
def account (b : Block) (activation : Nat := 0) : Account :=
  let depth := min window (b.number.toNat - (activation - 1))
  { nonce := 1, code := runtime, storage := slots b.number.toNat (b.history.take depth) }

/-- A fresh history-only world. Use `account` to include other
accounts in the same snapshot. -/
def world (b : Block) (activation : Nat := 0) : World :=
  if b.number.toNat < activation then {}
  else { accounts := ({} : Std.TreeMap Address Account).insert address (account b activation) }

/-- Process an actual parent hash once at block start. Execute whichever
code is installed, leaving an absent predeploy absent. The input is the
parent hash from the block header, independent of the opcode's cache. -/
def recordParent (oracle : Gas.Oracle .prague) (b : Block) (w : World) (parent : U256) :
    Except Gas.Missing World := do
  if b.number = 0 then return w
  let some (after, _) ← SystemCall.run oracle b w address parent.toBytes | return w
  return after

end History
end Omegyu.Evm.Prague
