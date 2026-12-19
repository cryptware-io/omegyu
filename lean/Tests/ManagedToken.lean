import Examples.Access.ManagedToken
import Omegyu.Check
import Tests.Unit

/-!
# The managed token, compiled

A contract composed of three library modules against its meaning: a
scripted scenario through the owner's, the pause's and the token's methods,
then generated calls of the methods.
-/

namespace Tests.ManagedToken

open Omegyu Omegyu.Check Omegyu.Std

private def control : Part [Address] Unit := Ownable.twoStep

/-- A repeated instance cannot silently acquire two setup hooks. -/
example : True := by
  fail_if_success
    have : ((control ++ control).on [Address] fun admin => (admin, admin)).cells.Pairwise
      Part.Cell.Distinct := by distinct_proof
  trivial

/-- Independent instances of the same component are valid. Deploying
them together also requires distinct public selectors. -/
example : ((control ++ Ownable.twoStep (Store.named "tests.second-owner")).on [Address]
    fun admin => (admin, admin)).cells.Pairwise Part.Cell.Distinct := by distinct_proof

/-- A well-typed extra selector must still respect both reservations. -/
private def reset : Method .unit := .procedure "reset" []
  (Initializable.version.ref.set (.const 0))

private def replace : Method .unit := .procedure "replace" []
  (ERC1967Proxy.Slots.store.implementation.set (.const 0))

example : True := by
  fail_if_success
    have : Initializable.claim.entry (reset.body (V := Ty.denote)) := by respect_storage
  fail_if_success
    have : Initializable.fixed.entry (replace.body (V := Ty.denote)) := by respect_storage
  trivial

def admin : Address := 0xad
def alice : Address := 0xa11ce
def bob : Address := 0xb0b
def token : Address := 0x7071

def word (n : Nat) : U256 := BitVec.ofNat 256 n

def deployed : Except String Deployed :=
  deploy Examples.ManagedToken.contract alice token (wordBytes [word 0xad, word 1000])

def returned (ws : List U256) : Ended := .returned (wordBytes ws)

/-- A revert with an error of the library. -/
def failed (e : ErrorDecl) (args : List U256) : Ended := .reverted (Failure.error e args).data

def encode (sig : Sig) (args : Values sig.params) : ByteArray :=
  calldata sig.name sig.params (Values.encode sig.params args)

def balanceOf (holder : Nat) : ByteArray := calldata "balanceOf" [.address] [word holder]
def transfer (to amount : Nat) : ByteArray :=
  calldata "transfer" [.address, .u256] [word to, word amount]
def approve (spender amount : Nat) : ByteArray :=
  calldata "approve" [.address, .u256] [word spender, word amount]
def transferFrom (sender to amount : Nat) : ByteArray :=
  calldata "transferFrom" [.address, .address, .u256] [word sender, word to, word amount]
def allowance (holder spender : Nat) : ByteArray :=
  calldata "allowance" [.address, .address] [word holder, word spender]
def mint (to amount : Nat) : ByteArray :=
  calldata "mint" [.address, .u256] [word to, word amount]
def nullary (name : String) : ByteArray := calldata name [] []

def nominate (to : Address) := encode IOwnable.transferOwnership.sig (to, ())
def owner := encode IOwnable.owner.sig ()
def nominee := encode IOwnable.pendingOwner.sig ()
def accept := encode IOwnable.acceptOwnership.sig ()
def renounce := encode IOwnable.renounceOwnership.sig ()

def unauthorized (who : Address) : Ended :=
  failed Ownable.Error.OwnableUnauthorizedAccount.decl [who.toWord]

def scenario : Test :=
  { name := "managed token: a scripted scenario ends as a caller expects"
    check := do
      let d ← deployed
      let (d, r) ← call d bob owner
      expect "the owner" r (returned [word 0xad])
      let (d, r) ← call d bob (balanceOf 0xad)
      expect "the owner's balance" r (returned [word 1000])
      let (d, r) ← call d bob (nullary "decimals")
      expect "the decimals" r (returned [word 18])
      let (d, r) ← call d admin (mint 0 10)
      expect "no public mint to the burn address" r (failed ERC20.Error.ERC20InvalidReceiver.decl [0])
      let (d, r) ← call d admin (transfer 0xa11ce 400)
      expect "a transfer" r (returned [word 1])
      let (d, r) ← call d alice (mint 0xa11ce 5)
      expect "a mint by a stranger" r
        (failed Ownable.Error.OwnableUnauthorizedAccount.decl [word 0xa11ce])
      let (d, r) ← call d admin (mint 0xb0b 50)
      expect "a mint by the owner" r (returned [])
      let (d, r) ← call d bob (nullary "totalSupply")
      expect "the supply after a mint" r (returned [word 1050])
      let (d, r) ← call d alice (approve 0xb0b 100)
      expect "an approval" r (returned [word 1])
      let (d, r) ← call d bob (transferFrom 0xa11ce 0xb0b 60)
      expect "a transfer of approved tokens" r (returned [word 1])
      let (d, r) ← call d bob (allowance 0xa11ce 0xb0b)
      expect "the allowance left" r (returned [word 40])
      let (d, r) ← call d bob (transferFrom 0xa11ce 0xb0b 41)
      expect "a transfer beyond the allowance" r
        (failed ERC20.Error.ERC20InsufficientAllowance.decl [word 0xb0b, word 40, word 41])
      let (d, r) ← call d alice (nullary "pause")
      expect "a pause by a stranger" r
        (failed Ownable.Error.OwnableUnauthorizedAccount.decl [word 0xa11ce])
      let (d, r) ← call d admin (nullary "pause")
      expect "a pause by the owner" r (returned [])
      let (d, r) ← call d alice (transfer 0xb0b 1)
      expect "a transfer while paused" r (failed Pausable.Error.EnforcedPause.decl [])
      let (d, r) ← call d admin (nullary "pause")
      expect "a second pause" r (failed Pausable.Error.EnforcedPause.decl [])
      let (d, r) ← call d admin (nullary "unpause")
      expect "a resumption" r (returned [])
      let (d, r) ← call d alice (transfer 0xb0b 1)
      expect "a transfer after resuming" r (returned [word 1])
      let (d, r) ← call d bob (nominate bob)
      expect "a stranger cannot nominate" r (unauthorized bob)
      let (d, r) ← call d admin (nominate bob)
      expect "nomination" r (returned [])
      let (d, r) ← call d alice nominee
      expect "pending successor" r (returned [bob.toWord])
      let (d, r) ← call d alice owner
      expect "no immediate handoff" r (returned [admin.toWord])
      let (d, r) ← call d bob (mint 0xb0b 1)
      expect "nominee cannot mint" r (unauthorized bob)
      let (d, r) ← call d bob (nullary "pause")
      expect "nominee cannot pause" r (unauthorized bob)
      let (d, r) ← call d admin (nominate alice)
      expect "replace" r (returned [])
      let (d, r) ← call d bob accept
      expect "obsolete nominee" r (unauthorized bob)
      let (d, r) ← call d admin (nominate 0)
      expect "cancel" r (returned [])
      let (d, r) ← call d alice accept
      expect "cancelled nominee" r (unauthorized alice)
      let (d, r) ← call d admin (nominate bob)
      expect "nominate again" r (returned [])
      let (d, r) ← call d bob accept
      expect "accept" r (returned [])
      let (d, r) ← call d bob nominee
      expect "consumed" r (returned [0])
      let (d, r) ← call d bob accept
      expect "no replay" r (unauthorized bob)
      let (d, r) ← call d admin (mint 0xad 1)
      expect "former owner" r (unauthorized admin)
      let (d, r) ← call d bob (mint 0xb0b 1)
      expect "new owner can mint" r (returned [])
      let (d, r) ← call d bob (balanceOf 0xb0b)
      expect "the new owner's balance" r (returned [word 112])
      let (d, r) ← call d bob (nominate alice)
      expect "nominate before renouncing" r (returned [])
      let (d, r) ← call d alice renounce
      expect "nominee cannot renounce" r (unauthorized alice)
      let (d, r) ← call d bob renounce
      expect "renounce" r (returned [])
      let (d, r) ← call d alice accept
      expect "renunciation cancels pending authority" r (unauthorized alice)
      let (d, r) ← call d alice owner
      expect "no owner" r (returned [0])
      let (d, r) ← call d 0 accept
      expect "zero cannot accept" r (unauthorized 0)
      let (_, r) ← call d 0 (mint 0xad 1)
      expect "zero cannot mint after renunciation" r (unauthorized 0) }

/-- A generated call: its sender and its data. -/
def generate (g : Gen) : (Address × ByteArray) × Gen :=
  let accounts := #[0xad, 0xa11ce, 0xb0b]
  let (sender, g) := g.next 3
  let (first, g) := g.next 3
  let (second, g) := g.next 3
  let (kind, g) := g.next 28
  let (amount, g) := g.next 600
  let a := accounts[first]!
  let b := accounts[second]!
  let data :=
    match kind with
    | 0 => nullary "totalSupply"
    | 1 => balanceOf a
    | 2 => allowance a b
    | 3 => owner
    | 4 => nullary "paused"
    | 5 => nullary "pause"
    | 6 => nullary "unpause"
    | 7 => mint a amount
    | 8 => mint a (2 ^ 256 - amount - 1)
    | 9 => nominate (BitVec.ofNat 160 a)
    | 10 => (transferFrom a b amount).extract 0 (4 + amount % 100)
    | 11 | 12 | 13 => approve a amount
    | 14 => approve a (2 ^ 256 - 1)
    | 15 | 16 | 17 | 18 => transferFrom a b amount
    | 19 => balanceOf (a + 2 ^ 200)
    | 20 => nominee
    | 21 => accept
    | 22 => nominate 0
    | _ => transfer a amount
  ((BitVec.ofNat 160 accounts[sender]!, data), g)

def generated : Test :=
  { name := "managed token: compiled code and meaning agree on 1500 generated calls"
    check := do
      let mut d ← deployed
      let mut g : Gen := ⟨7071⟩
      let mut returns := 0
      let mut reverts := 0
      for _ in [0:1500] do
        let ((sender, data), g') := generate g
        g := g'
        let (d', ended) ← call d sender data
        d := d'
        match ended with
        | .returned _ => returns := returns + 1
        | .reverted _ => reverts := reverts + 1
      unless returns ≥ 300 ∧ reverts ≥ 300 do
        throw s!"{returns} calls returned and {reverts} reverted" }

def tests : List Test := [scenario, generated]

end Tests.ManagedToken
