import Omegyu.Std.ERC.Vault.Law
import Omegyu.Check
import Omegyu.Std.ERC.ERC20
import Tests.Unit
import Tests.Vault.Unlocked

/-!
# The vault among other contracts

The vault with a token that tells a recipient of the tokens it receives and
a contract that uses the call to withdraw again.  The kernel computes the four basic
scenarios. All scenarios compare compiled code with the source semantics,
call by call.

The same attack is run on three vaults: one that pays before it debits,
which is drained; the vault without its lock, where the second withdrawal
finds the shares debited; and the vault, where it finds the lock.
-/

namespace Tests.Vault

set_option maxHeartbeats 2000000

open Omegyu Omegyu.Dsl Omegyu.Std Omegyu.Check

/-- Even the right signature cannot go to an arbitrary caller-selected destination. -/
example {ι : Operand} (c : Context) (gas : CallGas) (dest : Address) (amount : U256) :
    Stmt.Limited c (Vault.contract.runtime.forCall IERC4626.withdraw.sig (amount, dest, dest, ()) c)
      (.call (ι := ι) (.var (Vault.underlying c)) IERC20.transfer.sig .none
        (.var dest, .var amount, ()) gas) := by
  let allowed := Vault.contract.runtime.forCall IERC4626.withdraw.sig (amount, dest, dest, ()) c
  fail_if_success
    have : Stmt.Limited c allowed
        (.call (ι := ι) (.var dest) IERC20.transfer.sig .none (.var dest, .var amount, ())
          gas) := by
      restrict_calls
  restrict_calls

/-! ## A token that tells the recipient -/

/-- What the token calls on a recipient that asked for it. -/
structure IReceiver where
  /-- Tokens received from `sender`. -/
  onTokens (sender : Address) (amount : U256) : Call Unit
  deriving Interface

namespace HookToken

/-- The token's methods besides ERC-20's. -/
structure IHookToken where
  /-- Asks to be told of tokens received, or no longer. -/
  setHook (on : Bool) : Call Unit
  deriving Interface

/-- A token, and who asked to be told of tokens received. -/
structure State where
  token : ERC20.State
  hooked : Address → Bool
  deriving Storable

def state : StoreOf State := Store.root _

def hooks : ERC20.Hooks where
  beforeTransfer sender recipient amount := do
    let wants ← state.hooked[recipient].load
    whenever wants ((IReceiver.Handle.mk recipient).onTokens sender amount)

def own : IHookToken.Impl where
  setHook on := do state.hooked[caller] ≔ on

def contract : Contract :=
  (ERC20.module state.token {
    hooks, mint := some .anyone, metadata := some ⟨"Hook Token", "HOOK", 6⟩ } ++ own.module).deployed "HookToken"

end HookToken

/-! ## A vault that pays before it debits -/

namespace Careless

open Omegyu.Std.Vault (state) in
/-- The vault's withdrawal with the payment moved before the debit. -/
def withdraw : IERC4626.withdraw.Handler.Given Vault.Config := fun assets receiver owner => do
  require owner == caller else Settlement.Error.revert .TransferFailed
  let total ← state.totalAssets.load
  let supply ← state.token.totalSupply.load
  let shares ← val (Shares.toSharesUp Vault.virtual assets total supply)
  let held ← state.token.balances[owner].load
  require shares ≤ held else ERC20.Error.revert (.ERC20InsufficientBalance owner held shares)
  Settlement.pay .contract (← Vault.asset) receiver assets
  state.token.balances[owner] ≔ held - shares
  state.token.totalSupply ≔ supply - shares
  state.totalAssets ≔ total - assets
  return shares

set_option maxHeartbeats 2000000 in
def contract : Contract :=
  (Vault.shares ++ { Vault.impl Vault.virtual with withdraw }.module).deployed
    "CarelessVault" Vault.init

end Careless

/-! ## A depositor that withdraws again when it is paid -/

namespace Attacker

/-- The attacker's methods besides the receiver's. -/
structure IAttacker where
  /-- Deposits its own tokens and asks to be told of tokens received. -/
  prime (amount : U256) : Call Unit
  /-- Withdraws, and once more from inside the payment. -/
  attack (amount : U256) : Call Unit
  deriving Interface

/-- The vault it attacks, the vault's token, and the withdrawals left. -/
structure State where
  vault : Address
  token : Address
  rounds : U256
  deriving Storable

def state : StoreOf State := Store.root _

/-- The vault it attacks. -/
def target : CodeOf IERC4626.Handle := do return ⟨← state.vault.load⟩

def own : IAttacker.Impl where
  prime amount := do
    let vault ← target
    let asset ← state.token.load
    (HookToken.IHookToken.Handle.mk asset).setHook true
    discard <| (IERC20.Handle.mk asset).approve vault.address amount
    discard <| vault.deposit amount self
  attack amount := do
    state.rounds ≔ 1
    discard <| (← target).withdraw amount self self

def receiver : IReceiver.Impl where
  onTokens _ amount := do
    let left ← state.rounds.load
    whenever (Expr.lt 0 left) do
      state.rounds ≔ left - 1
      discard <| (← target).withdraw amount self self

def contract : Contract :=
  let ctor : Action [Address, Address] Unit := fun vault asset => do
    state.vault ≔ vault
    state.token ≔ asset
  (own.module ++ receiver.module).deployed "Attacker" ctor

end Attacker

/-! ## The scenarios -/

def alice : Address := 0xa11ce
def mallory : Address := 0xbad
def token : Address := 0x7070
def vault : Address := 0x7a017
def attacker : Address := 0xa77ac

def word (n : Nat) : U256 := BitVec.ofNat 256 n

/-- A transaction: who sends it, to which contract, and the call. -/
structure Tx where
  sender : Address
  target : Address
  sig : Sig
  args : List U256

/-- A depositor deposits and withdraws. -/
def honest : List Tx :=
  [ ⟨alice, token, IMint.mint.sig, [word 0xa11ce, word 1000]⟩,
    ⟨alice, token, IERC20.approve.sig, [word 0x7a017, word 400]⟩,
    ⟨alice, vault, IERC4626.deposit.sig, [word 400, word 0xa11ce]⟩,
    ⟨alice, vault, IERC4626.withdraw.sig, [word 150, word 0xa11ce, word 0xa11ce]⟩ ]

open Attacker (IAttacker) in
/-- A depositor and the attacker deposit; the attacker withdraws its 100
and, from inside the payment, 100 more. -/
def attack : List Tx :=
  [ ⟨alice, token, IMint.mint.sig, [word 0xa11ce, word 1000]⟩,
    ⟨alice, token, IMint.mint.sig, [word 0xa77ac, word 100]⟩,
    ⟨alice, token, IERC20.approve.sig, [word 0x7a017, word 400]⟩,
    ⟨alice, vault, IERC4626.deposit.sig, [word 400, word 0xa11ce]⟩,
    ⟨mallory, attacker, IAttacker.prime.sig, [word 100]⟩,
    ⟨mallory, attacker, IAttacker.attack.sig, [word 100]⟩ ]

/-- A depositor deposits 400 and donates 100, so that a share is worth more
than at first; a second depositor then deposits 7. -/
def priced : List Tx :=
  [ ⟨alice, token, IMint.mint.sig, [word 0xa11ce, word 1000]⟩,
    ⟨alice, token, IMint.mint.sig, [word 0xbad, word 100]⟩,
    ⟨alice, token, IERC20.approve.sig, [word 0x7a017, word 500]⟩,
    ⟨mallory, token, IERC20.approve.sig, [word 0x7a017, word 100]⟩,
    ⟨alice, vault, IERC4626.deposit.sig, [word 400, word 0xa11ce]⟩,
    ⟨alice, vault, Vault.IDonation.donate.sig, [word 100]⟩,
    ⟨mallory, vault, IERC4626.deposit.sig, [word 7, word 0xbad]⟩ ]

/-! ### Computed by the kernel -/

/-- A vault to run a scenario on: how it is deployed on each side. -/
structure Candidate where
  onChain : Chain → Except Failure Chain
  onNet : Net → Except String Net

/-- The vault. -/
def guarded : Candidate where
  onChain chain := chain.deploy Vault.contract vault alice (token, ())
  onNet net := net.deploy Vault.contract alice vault (token, ())

/-- The vault without its lock. -/
def unguarded : Candidate where
  onChain chain := chain.deploy unlocked vault alice (token, ())
  onNet net := net.deploy unlocked alice vault (token, ())

/-- The vault that pays before it debits. -/
def careless : Candidate where
  onChain chain := chain.deploy Careless.contract vault alice (token, ())
  onNet net := net.deploy Careless.contract alice vault (token, ())

/-- The three contracts deployed, with the given vault. -/
def deployed (candidate : Candidate) : Except Failure Chain := do
  let chain ← ({} : Chain).deploy HookToken.contract token alice ()
  let chain ← candidate.onChain chain
  chain.deploy Attacker.contract attacker mallory (vault, token, ())

/-- The chain after some transactions, each of which must succeed. -/
def run (chain : Chain) : List Tx → Except Failure Chain
  | [] => .ok chain
  | tx :: rest =>
    match chain.send tx.sender tx.target tx.sig tx.args with
    | .ok (_, chain) => run chain rest
    | .error failure => .error failure

/-- The tokens of the depositor, the vault and the attacker, then the
attacker's shares. -/
def observe (chain : Chain) : U256 × U256 × U256 × U256 :=
  let balances := ((chain.state token).root HookToken.State).token.balances
  (balances alice, balances vault, balances attacker,
    ((chain.state vault).root Vault.State).token.balances attacker)

/-- A deposit of 400 and a withdrawal of 150 leave 250 in the vault. -/
example : ((deployed guarded >>= (run · honest)).map observe)
    = .ok (750, 250, 0, 0) := by decide +kernel

/-- The vault that pays before it debits pays the attacker twice for
shares it held once: 200 tokens leave for 100 shares. -/
example : ((deployed careless >>= (run · attack)).map observe)
    = .ok (600, 300, 200, 0) := by decide +kernel

/-- Without its lock the vault still debits before it pays: the second
withdrawal finds no shares, and the attack reverts. -/
example : ((deployed unguarded >>= (run · attack)).map observe)
    = .error (.error ERC20.Error.ERC20InsufficientBalance.decl [word 0xa77ac, 0, 100000000]) := by decide +kernel

/-- The vault refuses the second withdrawal at entry. -/
example : ((deployed guarded >>= (run · attack)).map observe)
    = .error (.error Lock.Error.Reentered.decl []) := by decide +kernel

/-! ### On compiled code -/

def net (candidate : Candidate) : Except String Net := do
  let net ← Net.new.deploy HookToken.contract alice token ()
  let net ← candidate.onNet net
  net.deploy Attacker.contract mallory attacker (vault, token, ())

/-- Sends transactions on both sides; how the last one ended. -/
def play (net : Net) (txs : List Tx) : Except String (Net × Ended) := do
  let mut net := net
  let mut last : Ended := .returned .empty
  for tx in txs do
    let (net', ended) ← net.send tx.sender tx.target tx.sig tx.args
    net := net'
    last := ended
  return (net, last)

/-- What a view of a contract answers on both sides. -/
def ask (net : Net) (target : Address) (sig : Sig) (args : List U256) : Except String Ended := do
  return (← net.send alice target sig args).2

def returned (ws : List U256) : Ended := .returned (wordBytes ws)

def honestCompiled : Test :=
  { name := "vault: a deposit and a withdrawal, compiled code against meaning"
    check := do
      let (net, ended) ← play (← net guarded) honest
      expect "the withdrawal, which returns the shares burned" ended
        (returned [word 150000000])
      expect "the depositor's tokens"
        (← ask net token IERC20.balanceOf.sig [word 0xa11ce]) (returned [word 750])
      expect "the vault's tokens"
        (← ask net token IERC20.balanceOf.sig [word 0x7a017]) (returned [word 250])
      expect "the depositor's shares"
        (← ask net vault IERC20.balanceOf.sig [word 0xa11ce]) (returned [word 250000000])
      expect "the assets accounted for"
        (← ask net vault IERC4626.totalAssets.sig []) (returned [word 250])
      let (_, ended) ← net.send alice vault IERC4626.withdraw.sig [word 251, word 0xa11ce, word 0xa11ce]
      expect "a withdrawal of more than is held" ended
        (.reverted (Failure.error ERC20.Error.ERC20InsufficientBalance.decl
          [word 0xa11ce, word 250000000, word 251000000]).data) }

/-- Rounding against the caller, against values worked out by hand.  After
a deposit of 400 and a donation of 100 the vault prices 501 assets against
401,000,000 shares.  7 assets buy 7 * 401,000,000 / 501 = 5,602,794.41
shares, minted as 5,602,794.  With 508 assets against 406,602,794 shares, 7
assets cost 5,602,794.41 shares, burned as 5,602,795, one more than those
minted; 6 assets cost 4,802,395.20, burned as 4,802,396. -/
def rounding : Test :=
  { name := "vault: shares round against the caller, compiled code against meaning"
    check := do
      let (net, ended) ← play (← net guarded) priced
      expect "the shares 7 assets buy, rounded down" ended (returned [word 5602794])
      let (_, ended) ← net.send mallory vault IERC4626.withdraw.sig [word 7, word 0xbad, word 0xbad]
      expect "the same 7 assets cost one share more" ended
        (.reverted (Failure.error ERC20.Error.ERC20InsufficientBalance.decl
          [word 0xbad, word 5602794, word 5602795]).data)
      let (net, ended) ← net.send mallory vault IERC4626.withdraw.sig [word 6, word 0xbad, word 0xbad]
      expect "the shares 6 assets cost, rounded up" ended (returned [word 4802396])
      expect "the shares left"
        (← ask net vault IERC20.balanceOf.sig [word 0xbad]) (returned [word 800398])
      expect "the assets accounted for"
        (← ask net vault IERC4626.totalAssets.sig []) (returned [word 501])
      expect "the shares in existence"
        (← ask net vault IERC20.totalSupply.sig []) (returned [word 400800398])
      let (_, ended) ← net.send mallory vault IERC4626.deposit.sig [word 0, word 0xbad]
      expect "zero deposit" ended (returned [0]) }

def drained : Test :=
  { name := "vault: the attack drains a vault that pays before it debits, on both sides"
    check := do
      let (net, ended) ← play (← net careless) attack
      expect "the attack" ended (returned [])
      expect "the attacker's tokens"
        (← ask net token IERC20.balanceOf.sig [word 0xa77ac]) (returned [word 200])
      expect "the vault's tokens"
        (← ask net token IERC20.balanceOf.sig [word 0x7a017]) (returned [word 300]) }

def debited : Test :=
  { name := "vault: without the lock, the attack reverts on the debited shares, on both sides"
    check := do
      let (_, ended) ← play (← net unguarded) attack
      expect "the attack" ended
        (.reverted (Failure.error ERC20.Error.ERC20InsufficientBalance.decl
          [word 0xa77ac, word 0, word 100000000]).data) }

def locked : Test :=
  { name := "vault: the attack reverts with Reentered, on both sides"
    check := do
      let (net, ended) ← play (← net guarded) attack
      expect "the attack" ended (.reverted (Failure.error Lock.Error.Reentered.decl []).data)
      expect "the attacker's shares"
        (← ask net vault IERC20.balanceOf.sig [word 0xa77ac]) (returned [word 100000000]) }

/-- Price previews, share transfers, spending an exact allowance and an
unlimited one, and caller/owner/recipient separation. -/
def delegated : Test :=
  { name := "vault: ERC-4626 previews, limits, transferable shares and delegated exits"
    check := do
      let n ← net guarded
      let a := word 0xa11ce
      let b := word 0xbad
      let max := BitVec.allOnes 256
      expect "asset" (← ask n vault IERC4626.asset.sig []) (returned [word 0x7070])
      expect "six decimal asset plus six" (← ask n vault IERC20Metadata.decimals.sig [])
        (returned [12])
      expect "empty deposit capacity" (← ask n vault IERC4626.maxDeposit.sig [a])
        (returned [Vault.cap])
      expect "empty mint capacity" (← ask n vault IERC4626.maxMint.sig [a])
        (returned [Vault.cap * 1000000])
      expect "invalid receiver" (← ask n vault IERC4626.maxDeposit.sig [0]) (returned [0])
      let (n, _) ← play n (honest.take 2)
      let (n, result) ← n.send alice vault IERC4626.deposit.sig [100, b]
      expect "deposit for another" result (returned [100000000])
      let (n, result) ← n.send mallory vault IERC20.transfer.sig [a, 20000000]
      expect "transfer shares" result (returned [1])
      let (n, result) ← n.send alice vault IERC4626.mint.sig [20000000, a]
      expect "exact shares for assets" result (returned [20])
      expect "remaining capacity" (← ask n vault IERC4626.maxDeposit.sig [b])
        (returned [Vault.cap - 120])
      expect "withdraw limit" (← ask n vault IERC4626.maxWithdraw.sig [b]) (returned [80])
      expect "redeem limit" (← ask n vault IERC4626.maxRedeem.sig [b]) (returned [80000000])
      let (_, rejected) ← n.send alice vault IERC4626.withdraw.sig [7, a, b]
      expect "owner did not authorize" rejected
        (.reverted (Failure.error ERC20.Error.ERC20InsufficientAllowance.decl [a, 0, 7000000]).data)
      let (n, _) ← n.send mallory vault IERC20.approve.sig [a, 10000000]
      let (n, result) ← n.send alice vault IERC4626.withdraw.sig [7, a, b]
      expect "delegated withdrawal" result (returned [7000000])
      expect "allowance charged in shares" (← ask n vault IERC20.allowance.sig [b, a])
        (returned [3000000])
      let (n, _) ← n.send mallory vault IERC20.approve.sig [a, max]
      let (n, result) ← n.send alice vault IERC4626.redeem.sig [3000000, word 0xa77ac, b]
      expect "delegated redemption" result (returned [3])
      expect "third party paid" (← ask n token IERC20.balanceOf.sig [word 0xa77ac]) (returned [3])
      expect "unlimited survives" (← ask n vault IERC20.allowance.sig [b, a]) (returned [max])
      expect "balance burned" (← ask n vault IERC20.balanceOf.sig [b]) (returned [70000000])
      expect "supply burned" (← ask n vault IERC20.totalSupply.sig []) (returned [110000000])
      expect "assets paid out" (← ask n vault IERC4626.totalAssets.sig []) (returned [110]) }

def boundaries : Test :=
  { name := "vault: capacity, tiny deposits, preview rounding and exact mint payments"
    check := do
      let n ← net guarded
      let a := word 0xa11ce
      let v := word 0x7a017
      let (n, _) ← n.send alice token IMint.mint.sig [a, Vault.cap + 1]
      let (n, _) ← n.send alice token IERC20.approve.sig [v, BitVec.allOnes 256]
      let (full, result) ← n.send alice vault IERC4626.deposit.sig [Vault.cap, a]
      expect "full deposit" result (returned [Vault.cap * 1000000])
      expect "no more assets" (← ask full vault IERC4626.maxDeposit.sig [a]) (returned [0])
      expect "no more shares" (← ask full vault IERC4626.maxMint.sig [a]) (returned [0])
      expect "full withdrawal" (← ask full vault IERC4626.maxWithdraw.sig [a]) (returned [Vault.cap])
      let (_, rejected) ← full.send alice vault Vault.IDonation.donate.sig [1]
      expect "donations respect the cap" rejected
        (.reverted (Failure.error Vault.Error.CapacityExceeded.decl []).data)
      let (tiny, _) ← n.send alice vault Vault.IDonation.donate.sig [1000000]
      let (_, rejected) ← tiny.send alice vault IERC4626.deposit.sig [1, a]
      expect "dust cannot be donated by mistake" rejected
        (.reverted (Failure.error Vault.Error.ZeroShares.decl []).data)
      let (n, _) ← n.send alice vault IERC4626.deposit.sig [400, a]
      let (n, _) ← n.send alice vault Vault.IDonation.donate.sig [100]
      for (sig, input, output) in [
          (IERC4626.previewDeposit.sig, 7, 5602794), (IERC4626.convertToShares.sig, 7, 5602794),
          (IERC4626.previewWithdraw.sig, 7, 5602795), (IERC4626.previewMint.sig, 1000000, 2),
          (IERC4626.previewRedeem.sig, 1000000, 1), (IERC4626.convertToAssets.sig, 1000000, 1)] do
        expect sig.name (← ask n vault sig [word input]) (returned [word output])
      let (n, result) ← n.send alice vault IERC4626.mint.sig [1000000, a]
      expect "pay the ceiling" result (returned [2])
      let (_, result) ← n.send alice vault IERC4626.redeem.sig [1000000, a, a]
      expect "receive the floor" result (returned [1]) }

def tests : List Test := [honestCompiled, rounding, delegated, boundaries, drained, debited, locked]

end Tests.Vault
