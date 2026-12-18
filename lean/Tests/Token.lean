import Omegyu.Std.ERC.Token
import Omegyu.Check
import Tests.Unit

/-!
# The token, compiled

The compiled token against its meaning: a scripted scenario with the
results a caller must see, then generated calls, well formed and malformed,
on which the two must agree.
-/

namespace Tests.Token

open Omegyu Omegyu.Check Omegyu.Std Omegyu.Std.Token

def alice : Address := 0xa11ce
def bob : Address := 0xb0b
def carol : Address := 0xca401
def token : Address := 0x7070

def word (n : Nat) : U256 := BitVec.ofNat 256 n

def deployed : Except String Deployed :=
  deploy contract alice token (wordBytes [word 1000])

def encode (sig : Sig) (words : List U256) : ByteArray := calldata sig.name sig.params words

def totalSupply : ByteArray := encode IERC20.totalSupply.sig []
def balanceOf (holder : Nat) : ByteArray := encode IERC20.balanceOf.sig [word holder]
def transfer (to amount : Nat) : ByteArray :=
  encode IERC20.transfer.sig [word to, word amount]

def returned (ws : List U256) : Ended := .returned (wordBytes ws)

def scenario : Test :=
  { name := "token: a scripted scenario ends as a caller expects"
    check := do
      let d ← deployed
      let (d, r) ← call d bob totalSupply
      expect "the supply" r (returned [word 1000])
      let (d, r) ← call d bob (balanceOf 0xa11ce)
      expect "the deployer's balance" r (returned [word 1000])
      let (d, r) ← call d alice (transfer 0xb0b 300)
      expect "a transfer" r (returned [word 1])
      expect "the logs after a transfer" d.world.logs.size 2
      let (d, r) ← call d carol (balanceOf 0xa11ce)
      expect "the sender's balance" r (returned [word 700])
      let (d, r) ← call d carol (balanceOf 0xb0b)
      expect "the recipient's balance" r (returned [word 300])
      let (d, r) ← call d bob (transfer 0xa11ce 301)
      expect "a transfer of more than is held" r
        (.reverted (Failure.error ERC20.Error.ERC20InsufficientBalance.decl
          [bob.toWord, word 300, word 301]).data)
      let (d, r) ← call d bob (balanceOf (2 ^ 160))
      expect "an address with high bits set" r (.reverted .empty)
      let (d, r) ← call d bob (encode IMint.mint.sig [bob.toWord, word 1])
      expect "a method the token does not have" r (.reverted .empty)
      let (d, r) ← call d bob totalSupply (value := 1)
      expect "ether sent to a method that takes none" r (.reverted .empty)
      let (d, r) ← call d bob ((transfer 0xa11ce 1).extract 0 67)
      expect "a call one byte short" r (.reverted .empty)
      let (_, r) ← call d alice (transfer 0xa11ce 700)
      expect "a transfer to oneself" r (returned [word 1]) }

/-- A generated call: its sender and its data. -/
def generate (g : Gen) : (Address × ByteArray) × Gen :=
  let holders := #[0xa11ce, 0xb0b, 0xca401]
  let (sender, g) := g.next 3
  let (to, g) := g.next 3
  let (kind, g) := g.next 12
  let (amount, g) := g.next 1200
  let (cut, g) := g.next 70
  let data :=
    match kind with
    | 0 => totalSupply
    | 1 | 2 => balanceOf holders[to]!
    | 3 => balanceOf (holders[to]! + 2 ^ 160 * (amount + 1))
    | 4 => (transfer holders[to]! amount).extract 0 cut
    | 5 => encode IERC20.approve.sig [word holders[to]!, word amount]
    | 6 => transfer holders[to]! (2 ^ 256 - 1 - amount)
    | 7 => encode IERC20.transferFrom.sig [alice.toWord, word holders[to]!, word amount]
    | 8 => encode IERC20.allowance.sig [word holders[to]!, word holders[sender]!]
    | _ => transfer holders[to]! amount
  ((BitVec.ofNat 160 holders[sender]!, data), g)

def generated : Test :=
  { name := "token: compiled code and meaning agree on 500 generated calls"
    check := do
      let mut d ← deployed
      let mut g : Gen := ⟨20261212⟩
      let mut returns := 0
      let mut reverts := 0
      for _ in [0:500] do
        let ((sender, data), g') := generate g
        g := g'
        let (d', ended) ← call d sender data
        d := d'
        match ended with
        | .returned _ => returns := returns + 1
        | .reverted _ => reverts := reverts + 1
      -- Both ways of ending must be well represented for the test to mean much.
      unless returns ≥ 100 ∧ reverts ≥ 100 do
        throw s!"{returns} calls returned and {reverts} reverted" }

def delegation : Test :=
  { name := "token: exact and unlimited approvals, invalid addresses and rollback"
    check := do
      let n ← Net.new.deploy contract alice token (1000, ())
      let (n, r) ← n.call alice token IERC20.approve.sig (bob, 110, ())
      expect "approve" r (returned [1])
      let (n, _) ← n.call alice token IERC20.approve.sig (carol, 17, ())
      let (n, r) ← n.call bob token IERC20.transferFrom.sig (alice, carol, 100, ())
      expect "transferFrom" r (returned [1])
      let (n, r) ← n.call bob token IERC20.transferFrom.sig (alice, carol, 11, ())
      expect "reject excess" r (.reverted (Failure.error
        ERC20.Error.ERC20InsufficientAllowance.decl [bob.toWord, 10, 11]).data)
      let (n, r) ← n.call bob token IERC20.transferFrom.sig (alice, 0, 5, ())
      expect "zero receiver" r (.reverted (Failure.error ERC20.Error.ERC20InvalidReceiver.decl
        [0]).data)
      let (n, r) ← n.call bob token IERC20.allowance.sig (alice, bob, ())
      expect "failed transfer cannot spend allowance" r (returned [10])
      let (n, r) ← n.call bob token IERC20.allowance.sig (alice, carol, ())
      expect "independent approval" r (returned [17])
      let (n, r) ← n.call alice token IERC20.approve.sig (0, 1, ())
      expect "invalid spender" r (.reverted (Failure.error ERC20.Error.ERC20InvalidSpender.decl
        [0]).data)
      let max := BitVec.allOnes 256
      let (n, _) ← n.call alice token IERC20.approve.sig (bob, max, ())
      let (n, _) ← n.call bob token IERC20.transferFrom.sig (alice, bob, 200, ())
      let (n, r) ← n.call bob token IERC20.allowance.sig (alice, bob, ())
      expect "unlimited" r (returned [max])
      let (n, r) ← n.call bob token IERC20.transfer.sig (alice, 0, ())
      expect "zero transfers still emit" r (returned [1])
      expect "issuance, approvals and transfers" n.world.logs.size 7
      for (account, amount) in [(alice, 700), (bob, 200), (carol, 100)] do
        let (_, r) ← n.call alice token IERC20.balanceOf.sig (account, ())
        expect "balance" r (returned [word amount])
      let (_, r) ← n.call bob token IERC20.totalSupply.sig ()
      expect "fixed supply" r (returned [1000]) }

def tests : List Test := [scenario, delegation, generated]

end Tests.Token
