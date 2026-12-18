import Omegyu.Crypto.Keccak
import Omegyu.Evm.World

/-!
# Contract creation

CREATE uses the nonce before the creator increments it. CREATE2 uses
the salt and init code instead. Both reserve a nonce on the creator
even if the destination is occupied or the constructor later reverts.
-/

namespace Omegyu.Evm

namespace Creation

/-- The RLP of an unsigned 64-bit nonce. Zero encodes the empty string. -/
def nonceRlp (n : BitVec 64) : ByteArray :=
  if n = 0 then ⟨#[0x80]⟩
  else if n.toNat < 128 then ⟨#[UInt8.ofNat n.toNat]⟩
  else
    let bytes := ((U256.toBytes (n.setWidth 256)).data.toList.drop 24).dropWhile (· == 0)
    ⟨(UInt8.ofNat (0x80 + bytes.length) :: bytes).toArray⟩

/-- The hash input of CREATE or CREATE2. The RLP list has a short
header because the address takes 21 bytes and the nonce at most nine. -/
def preimage (creator : Address) (nonce : BitVec 64) (init : ByteArray) :
    Option U256 → ByteArray
  | none =>
    let seq := nonceRlp nonce
    ⟨#[UInt8.ofNat (0xc0 + 21 + seq.size), 0x94]⟩ ++
      creator.toWord.toBytes.extract 12 32 ++ seq
  | some salt =>
    ⟨#[0xff]⟩ ++ creator.toWord.toBytes.extract 12 32 ++ salt.toBytes ++ Keccak.hash init

/-- The low 160 bits of the creation hash. -/
def address (creator : Address) (nonce : BitVec 64) (init : ByteArray) (salt : Option U256) :
    Address :=
  Address.ofWord (U256.ofBytes (Keccak.hash (preimage creator nonce init salt)))

/-- The parent resumes with the first world on failure. Only the
constructor sees the payment and newly occupied address at entry. -/
inductive Start where
  | refused (rollback : World)
  | enter (rollback initial : World)

end Creation

namespace World

/-- Advance the creator's nonce after the overflow check. -/
def bump (w : World) (creator : Address) (_ : (w.account creator).nonce ≠ -1) : World :=
  let acct := w.account creator
  { w with accounts := w.accounts.insert creator { acct with nonce := acct.nonce + 1 } }

/-- A fresh contract keeps any pre-existing balance. Its nonce starts
at one before its constructor can call another account. -/
def newborn (w : World) (target : Address) : World :=
  { w with accounts := w.accounts.insert target { nonce := 1, balance := (w.account target).balance } }

/-- Prepare a child at the computed address after checking call depth.
An unfunded attempt or a full nonce leaves the parent unchanged. -/
def beginCreation (w : World) (creator target : Address) (value : U256) : Creation.Start :=
  if full : (w.account creator).nonce = -1 then .refused w
  else
    let reserved := w.bump creator full
    match reserved.transfer creator target value with
    | none => .refused w
    | some paid =>
      let dest := w.account target
      if dest.nonce ≠ 0 ∨ dest.code.size ≠ 0 then .refused reserved
      else .enter reserved (paid.newborn target)

/-- Install the constructor's result without resetting the state it wrote. -/
def installCode (w : World) (a : Address) (code : ByteArray) : World :=
  { w with accounts := w.accounts.insert a { w.account a with code } }

end World
end Omegyu.Evm
