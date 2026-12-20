import Omegyu.Compile.Law.Inventory
import Omegyu.Logic.Handler
import Omegyu.Std.ERC.Vault
import Omegyu.Std.ERC.Vault.Law.Resources
import Omegyu.Logic.Derive
import Omegyu.Std.ERC.ERC20.Law
import Omegyu.Std.Security.Lock.Law
import Omegyu.Std.Security.Restricted.Law
import Omegyu.Std.Finance.Shares.Law

/-!
# Laws of the installed ERC-4626 vault

The accounting laws observe the state handed to the asset and its answer.
An arbitrary oracle can change state or lie about a transfer. Settlement
requires a faithful non-rebasing token without transfer fees. The lock laws
cover callbacks from arbitrary contracts in the source world.

Well-typed mutations checked with passing controls

* Omitting donation broke `routes`. Changing the preview's final state
  broke `price_of_quote`. Rounding the cost of a mint down broke `previews`.
* Clearing other accounts before payment broke `enter_ok`, `exit_ok` and
  `donate_counts`.
* Reversing rounding separately in deposit, mint, withdraw and redeem broke
  `deposit_mints`, `mint_costs`, `withdraw_pays` and `redeem_pays`. The
  price, round trip and loss bounds depend on these results.
* Issuing to the caller, collecting from self, dropping the dust guard
  and changing the Deposit owner each broke `enter_ok`.
* Skipping approval, charging assets as allowance, paying the caller,
  ignoring false and changing the Withdraw owner each broke `exit_ok`.
  Issuing shares on donation broke `donate_counts`.
* Increasing the cap by one broke `room_fits`. Reversing the receiver
  check broke `limits_of_quote`. Swapping the two limits also broke
  it in isolation with the cap opaque and the reflexivity terms typed
  explicitly, avoiding recursion into the constant. Reading the caller's
  shares for maxRedeem or rounding maxWithdraw up broke `exits_of_quote`.
* Adding approval to donation broke `calls`. This test used the
  underlying locked contract before the surface check.
* Redirecting either the decimals lookup or a payment to the caller, or
  omitting transfer from the permitted surface, failed the call policy on `contract`.
* The resource laws in `Vault/Law/Resources.lean` cover the same installed
  inventory. Omitting redemption and replacing transferFrom by transfer each
  broke `Pricing.inventory`. Reversing the certificate rows broke
  `MethodTable.complete`. Omitting the child bill broke `MethodTable.settlement`.
-/

namespace Omegyu.Std.Vault

open Omegyu Omegyu.Dsl Omegyu.Std

def underlying (c : Context) : Address := (c.immutable Config).asset

set_option maxHeartbeats 1500000

def held (s : Omegyu.State) (holder : Address) : U256 := (s.root State).token.balances holder

def allowance (s : Omegyu.State) (owner spender : Address) : U256 :=
  (s.root State).token.allowances owner spender

def supply (s : Omegyu.State) : U256 := (s.root State).token.totalSupply

def assets (s : Omegyu.State) : U256 := (s.root State).totalAssets

theorem held_get (s : Omegyu.State) (holder : Address) :
    held s holder = s.get ((Root.of State).place.fst.snd.fst.get holder) := rfl

theorem allowance_get (s : Omegyu.State) (o sp : Address) :
    allowance s o sp = s.get (((Root.of State).place.fst.snd.snd.get o).get sp) := rfl

theorem supply_get (s : Omegyu.State) :
    supply s = s.get (Root.of State).place.fst.fst := rfl

theorem assets_get (s : Omegyu.State) : assets s = s.get (Root.of State).place.snd := rfl

private theorem asset_apply (ρ : Ty) (k : Expr Ty.denote .address → Stmt Ty.denote Config ρ) :
    asset ρ k = Stmt.immutable.bind fun x => k (Config.Expr.asset (.var x)) := rfl

private theorem var_eval (c : Context) (x : U256) :
    (Expr.var x : Expr Ty.denote .u256).eval c = .ok x := by
  simp only [Expr.eval, Except.pure_eq]

/-- The lowered dispatch table contains the ERC-4626 surface and the
donation method. The vault has no plain ether receiver. -/
theorem routes : Compile.Dispatch contract (IERC4626.schema.methods ++ IDonation.interface) :=
  { methods := rfl, receive := rfl }

/-- Each successful preview returns the specified natural number and
leaves the full state unchanged. -/
def Prices (run : U256 → Context → Omegyu.State → Result U256)
    (price : Nat → Nat → Nat → Nat) : Prop :=
  ∀ x c s y t, run x c s = .ok (y, t) →
    y.toNat = price x.toNat (assets s).toNat (supply s).toNat ∧ t = s

private theorem price_of_quote (convert : Conversion) (price : Nat → Nat → Nat → Nat)
    (correct : ∀ (x a b y : U256) (c : Context),
      (convert (.var x) (.var a) (.var b)).eval c = .ok y →
      y.toNat = price x.toNat a.toNat b.toNat) :
    Prices (IERC4626.previewDeposit.sig.implement (ι := Config) (quote convert)).run price := by
  intro x c s y t ok
  change (IERC4626.previewDeposit.sig.implement (ι := Config) (quote convert)).call
    (x, ()) c s = .ok (y, t) at ok
  simp only [quote, state, evm_simp] at ok
  obtain ⟨_, priced, rfl, rfl⟩ := ok
  exact ⟨correct x (assets s) (supply s) _ c priced, rfl⟩

/-- The installed previews round deposits and redemptions down,
and mints and withdrawals up. Both conversion methods round down. -/
theorem previews :
    Prices (contract.handler IERC4626.previewDeposit.sig).run virtual.sharesDown ∧
    Prices (contract.handler IERC4626.previewMint.sig).run virtual.assetsUp ∧
    Prices (contract.handler IERC4626.previewWithdraw.sig).run virtual.sharesUp ∧
    Prices (contract.handler IERC4626.previewRedeem.sig).run virtual.assetsDown ∧
    Prices (contract.handler IERC4626.convertToShares.sig).run virtual.sharesDown ∧
    Prices (contract.handler IERC4626.convertToAssets.sig).run virtual.assetsDown := by
  have deposit := price_of_quote (Shares.toSharesDown virtual) virtual.sharesDown
    fun x a b _ c => Shares.toSharesDown_ok virtual (var_eval c x) (var_eval c a) (var_eval c b)
  have mint := price_of_quote (Shares.toAssetsUp virtual) virtual.assetsUp
    fun x a b _ c => Shares.toAssetsUp_ok virtual (var_eval c x) (var_eval c a) (var_eval c b)
  have withdraw := price_of_quote (Shares.toSharesUp virtual) virtual.sharesUp
    fun x a b _ c => Shares.toSharesUp_ok virtual (var_eval c x) (var_eval c a) (var_eval c b)
  have redeem := price_of_quote (Shares.toAssetsDown virtual) virtual.assetsDown
    fun x a b _ c => Shares.toAssetsDown_ok virtual (var_eval c x) (var_eval c a) (var_eval c b)
  exact ⟨deposit, mint, withdraw, redeem, deposit, redeem⟩

theorem calls : contract.calls = [.method IERC20Metadata.decimals.sig,
    .method IERC20.transferFrom.sig, .method IERC20.transfer.sig] := by decide +kernel

/-- Across all installed entries, including reverting paths, the vault
cannot distinguish worlds that agree on its two permitted asset calls. -/
theorem payment_frame (m : Method contract.immutables) (installed : m ∈ contract.entries)
    (args : Values m.params)
    (c : Context) {o o' : Oracle} (agree : (Surface.methods (underlying c)
      [IERC20.transferFrom.sig, IERC20.transfer.sig]).Agree c o o') (s : Omegyu.State) :
    m.call args (c.within o') s = m.call args (c.within o) s :=
  contract.restricted.frame m installed args c agree s

theorem refused_while_held :
    contract.All fun m => m.mutability ≠ .view → Lock.Refused Lock.default m :=
  Contract.all_around fun m _ writes => Lock.mutations_refused Lock.default m writes

/-- The beneficiary receives exactly the shares issued. Payment comes
from the caller and must be acknowledged by the constructor's asset. -/
def Issued (c : Context) (s s' : Omegyu.State) (a b : U256) (r : Address) : Prop :=
  r ≠ 0 ∧ (a ≠ 0 → 0 < b.toNat) ∧
  ∃ asked out after,
    (held asked r).toNat = (held s r).toNat + b.toNat ∧
    (supply asked).toNat = (supply s).toNat + b.toNat ∧
    (assets asked).toNat = (assets s).toNat + a.toNat ∧
    assets asked ≤ cap ∧ (∀ h, h ≠ r → held asked h = held s h) ∧
    asked.others = s.others ∧ asked.transient = s.transient ∧
    asked.logs = ⟨ERC20.Event.Transfer.decl, (0, r, b, ())⟩ :: s.logs ∧
    c.oracle.respond c.toEnv ⟨underlying c, 0, .method IERC20.transferFrom.sig
      (Ty.address.encode c.caller ++ (Ty.address.encode c.self ++ [a]))⟩ asked = .ok (out, after) ∧
    received .bool out = .ok true ∧
    s' = after.log ⟨IERC4626.Event.Deposit.decl, (c.caller, r, a, b, ())⟩

private theorem enter_ok {c : Context} {s s' : Omegyu.State} {a b answer got : U256} {r : Address}
    (ok : (enter (.var a) (.var b) (.var r) .u256 fun _ => .ret (.var answer)).run c s =
      .ok (got, s')) : answer = got ∧ Issued c s s' a b r := by
  simp only [enter, ERC20.mint, asset_apply, Settlement.collect, Settlement.pay,
    state, Config.Expr.asset, evm_simp] at ok
  simp at ok
  obtain ⟨pos, _, ⟨fits, rfl⟩, bound, valid, _, ⟨grows, rfl⟩, _, ⟨credit, rfl⟩,
    out, after, paid, yes, rfl, rfl⟩ := ok
  refine ⟨rfl, valid, ?_, _, out, after, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, paid, ?_, rfl⟩
  · intro nonzero
    exact BitVec.lt_def.mp ((pos.resolve_left nonzero).2)
  · simp [held_get, Root.place, evm_simp] at credit ⊢
    exact credit
  · simp [supply_get, Root.place, evm_simp] at grows ⊢
    exact grows
  · simp [assets_get, Root.place, evm_simp]
    exact fits
  · simp [assets_get, Root.place, evm_simp]
    exact bound
  · intro h other
    simp [held_get, Root.place, evm_simp, other]
  · rfl
  · rfl
  · rfl
  · simp only [evm_simp]
    simp [yes]

/-- Delegation consumes share allowance. Self exits and unlimited approvals
leave it intact. -/
def Authorized (c : Context) (s asked : Omegyu.State) (o : Address) (b : U256) : Prop :=
  if c.caller = o ∨ allowance s o c.caller = BitVec.allOnes 256 then
    allowance asked o c.caller = allowance s o c.caller
  else
    (allowance asked o c.caller).toNat + b.toNat = (allowance s o c.caller).toNat

def Paid (c : Context) (s s' : Omegyu.State) (a b : U256) (r o : Address) : Prop :=
  ∃ asked out after,
    Authorized c s asked o b ∧
    (held asked o).toNat + b.toNat = (held s o).toNat ∧
    (supply asked).toNat + b.toNat = (supply s).toNat ∧
    (assets asked).toNat + a.toNat = (assets s).toNat ∧
    (∀ h, h ≠ o → held asked h = held s h) ∧ asked.others = s.others ∧
    asked.transient = s.transient ∧
    asked.logs = ⟨ERC20.Event.Transfer.decl, (o, 0, b, ())⟩ :: s.logs ∧
    c.oracle.respond c.toEnv ⟨underlying c, 0, .method IERC20.transfer.sig
      (Ty.address.encode r ++ [a])⟩ asked = .ok (out, after) ∧
    received .bool out = .ok true ∧
    s' = after.log ⟨IERC4626.Event.Withdraw.decl, (c.caller, r, o, a, b, ())⟩

private theorem exit_ok {c : Context} {s s' : Omegyu.State} {a b answer got : U256} {r o : Address}
    (ok : (exit (.var a) (.var b) (.var r) (.var o) .u256 fun _ => .ret (.var answer)).run c s =
      .ok (got, s')) : answer = got ∧ Paid c s s' a b r o := by
  simp only [exit, ERC20.spend, ERC20.unlimited, ERC20.burn, asset_apply, Settlement.pay, state,
    Config.Expr.asset, evm_simp] at ok
  simp at ok
  obtain ⟨mid, auth, _, _, _, ⟨covered, rfl⟩, _, ⟨issued, rfl⟩, _, ⟨kept, rfl⟩,
    out, after, paid, yes, rfl, rfl⟩ := ok
  refine ⟨rfl, _, out, after, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, paid, ?_, rfl⟩
  · rcases auth with ⟨other, (⟨limited, _, _, ⟨enough, rfl⟩, rfl⟩ | ⟨inf, rfl⟩)⟩ | ⟨same, rfl⟩
    · simp [Authorized, allowance_get, Root.place, evm_simp, other, BitVec.allOnes]
      split
      · exact absurd ‹_› limited
      · bv_omega
    · simp [Authorized, allowance_get, Root.place, evm_simp, BitVec.allOnes, inf]
    · simp [Authorized, allowance_get, Root.place, evm_simp, same]
  · rcases auth with ⟨_, (⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩)⟩ | ⟨_, rfl⟩ <;>
      simp [held_get, Root.place, evm_simp] at covered ⊢ <;> bv_omega
  · rcases auth with ⟨_, (⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩)⟩ | ⟨_, rfl⟩ <;>
      simp [supply_get, Root.place, evm_simp] at issued ⊢ <;> bv_omega
  · rcases auth with ⟨_, (⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩)⟩ | ⟨_, rfl⟩ <;>
      simp [assets_get, Root.place, evm_simp] at kept ⊢ <;> bv_omega
  · intro h other
    rcases auth with ⟨_, (⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩)⟩ | ⟨_, rfl⟩ <;>
      simp [held_get, Root.place, evm_simp, other]
  · rcases auth with ⟨_, (⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩)⟩ | ⟨_, rfl⟩ <;> rfl
  · rcases auth with ⟨_, (⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩)⟩ | ⟨_, rfl⟩ <;> rfl
  · rcases auth with ⟨_, (⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩)⟩ | ⟨_, rfl⟩ <;> rfl
  · simp only [evm_simp]
    simp [yes]

theorem deposit_mints (v : Shares.Virtual) (c : Context) (s s' : Omegyu.State)
    (a b : U256) (r : Address)
    (ok : (IERC4626.deposit.sig.implement (deposit v)).call (a, r, ()) c s = .ok (b, s')) :
    b.toNat = v.sharesDown a.toNat (assets s).toNat (supply s).toNat ∧
    Issued c s s' a b r := by
  simp only [deposit, quote, state, evm_simp] at ok
  obtain ⟨_, priced, ran⟩ := ok
  obtain ⟨rfl, done⟩ := enter_ok ran
  exact ⟨Shares.toSharesDown_ok v (var_eval c _) (var_eval c _) (var_eval c _) priced, done⟩

theorem mint_costs (v : Shares.Virtual) (c : Context) (s s' : Omegyu.State)
    (a b : U256) (r : Address)
    (ok : (IERC4626.mint.sig.implement (mint v)).call (b, r, ()) c s = .ok (a, s')) :
    a.toNat = v.assetsUp b.toNat (assets s).toNat (supply s).toNat ∧
    Issued c s s' a b r := by
  simp only [mint, quote, state, evm_simp] at ok
  obtain ⟨_, priced, ran⟩ := ok
  obtain ⟨rfl, done⟩ := enter_ok ran
  exact ⟨Shares.toAssetsUp_ok v (var_eval c _) (var_eval c _) (var_eval c _) priced, done⟩

theorem withdraw_pays (v : Shares.Virtual) (c : Context) (s s' : Omegyu.State)
    (a b : U256) (r o : Address)
    (ok : (IERC4626.withdraw.sig.implement (withdraw v)).call (a, r, o, ()) c s = .ok (b, s')) :
    b.toNat = v.sharesUp a.toNat (assets s).toNat (supply s).toNat ∧
    Paid c s s' a b r o := by
  simp only [withdraw, quote, state, evm_simp] at ok
  obtain ⟨_, priced, ran⟩ := ok
  obtain ⟨rfl, done⟩ := exit_ok ran
  exact ⟨Shares.toSharesUp_ok v (var_eval c _) (var_eval c _) (var_eval c _) priced, done⟩

theorem redeem_pays (v : Shares.Virtual) (c : Context) (s s' : Omegyu.State)
    (a b : U256) (r o : Address)
    (ok : (IERC4626.redeem.sig.implement (redeem v)).call (b, r, o, ()) c s = .ok (a, s')) :
    a.toNat = v.assetsDown b.toNat (assets s).toNat (supply s).toNat ∧
    Paid c s s' a b r o := by
  simp only [redeem, quote, state, evm_simp] at ok
  obtain ⟨_, priced, ran⟩ := ok
  obtain ⟨rfl, done⟩ := exit_ok ran
  exact ⟨Shares.toAssetsDown_ok v (var_eval c _) (var_eval c _) (var_eval c _) priced, done⟩

theorem donate_counts (c : Context) (s s' : Omegyu.State) (a : U256)
    (ok : (IDonation.donate.sig.implement donate).call (a, ()) c s = .ok ((), s')) :
    ∃ asked out after,
      (assets asked).toNat = (assets s).toNat + a.toNat ∧
      assets asked ≤ cap ∧ supply asked = supply s ∧
      (∀ holder, held asked holder = held s holder) ∧ asked.others = s.others ∧ asked.transient = s.transient ∧
      c.oracle.respond c.toEnv ⟨underlying c, 0, .method IERC20.transferFrom.sig
        (Ty.address.encode c.caller ++ (Ty.address.encode c.self ++ [a]))⟩ asked = .ok (out, after) ∧
      received .bool out = .ok true ∧ s' = after.log ⟨Event.Donated.decl, (c.caller, a, ())⟩ := by
  simp only [donate, asset_apply, Settlement.collect, Settlement.pay,
    state, Config.Expr.asset, evm_simp] at ok
  simp at ok
  obtain ⟨_, ⟨fits, rfl⟩, bound, out, after, paid, yes, rfl⟩ := ok
  refine ⟨_, out, after, ?_, ?_, ?_, ?_, ?_, ?_, paid, ?_, rfl⟩
  · simp [assets_get, evm_simp]
    exact fits
  · simp [assets_get, evm_simp]
    exact bound
  · simp [supply_get, evm_simp]
  · intro holder
    simp [held_get, evm_simp]
  · rfl
  · rfl
  · simp only [evm_simp]
    simp [yes]

/-- The price, compared without division. -/
def PriceKept (v : Shares.Virtual) (before after : Omegyu.State) : Prop :=
  ((assets before).toNat + v.assets.toNat) * ((supply after).toNat + v.shares.toNat)
    ≤ ((assets after).toNat + v.assets.toNat) * ((supply before).toNat + v.shares.toNat)

/-- Price at the actual external payment boundary. -/
def Priced (v : Shares.Virtual) (c : Context) (s : Omegyu.State) (req : Request) : Prop :=
  ∃ asked out after, c.oracle.respond c.toEnv ⟨underlying c, 0, req⟩ asked = .ok (out, after) ∧
    PriceKept v s asked

def collect (c : Context) (a : U256) : Request :=
  .method IERC20.transferFrom.sig (Ty.address.encode c.caller ++ (Ty.address.encode c.self ++ [a]))

def pay (r : Address) (a : U256) : Request :=
  .method IERC20.transfer.sig (Ty.address.encode r ++ [a])

private theorem Issued.priced {v : Shares.Virtual} {c : Context} {s s' : Omegyu.State}
    {a b : U256} {r : Address} (done : Issued c s s' a b r)
    (price : b.toNat ≤ v.sharesDown a.toNat (assets s).toNat (supply s).toNat) :
    Priced v c s (collect c a) := by
  obtain ⟨_, _, asked, out, after, _, issued, counted, _, _, _, _, _, answered, _, _⟩ := done
  refine ⟨asked, out, after, answered, ?_⟩
  rw [PriceKept, issued, counted]
  exact v.mint_keeps_price _ _ _ _ price

private theorem Paid.priced {v : Shares.Virtual} {c : Context} {s s' : Omegyu.State}
    {a b : U256} {r o : Address} (done : Paid c s s' a b r o)
    (price : v.sharesUp a.toNat (assets s).toNat (supply s).toNat ≤ b.toNat) :
    Priced v c s (pay r a) := by
  obtain ⟨asked, out, after, _, _, issued, counted, _, _, _, _, answered, _, _⟩ := done
  refine ⟨asked, out, after, answered, ?_⟩
  rw [PriceKept, show (supply asked).toNat = (supply s).toNat - b.toNat by omega,
    show (assets asked).toNat = (assets s).toNat - a.toNat by omega]
  exact v.burn_keeps_price _ _ _ _ price (by omega) (by omega)

theorem deposit_keeps_price (v : Shares.Virtual) (c : Context) (s s' : Omegyu.State)
    (a b : U256) (r : Address)
    (ok : (IERC4626.deposit.sig.implement (deposit v)).call (a, r, ()) c s = .ok (b, s')) :
    Priced v c s (collect c a) := by
  obtain ⟨price, done⟩ := deposit_mints v c s s' a b r ok
  exact done.priced (Nat.le_of_eq price)

theorem mint_keeps_price (v : Shares.Virtual) (c : Context) (s s' : Omegyu.State)
    (a b : U256) (r : Address)
    (ok : (IERC4626.mint.sig.implement (mint v)).call (b, r, ()) c s = .ok (a, s')) :
    Priced v c s (collect c a) := by
  obtain ⟨price, done⟩ := mint_costs v c s s' a b r ok
  exact done.priced ((v.assetsUp_le_iff _ _ _ _).mp (Nat.le_of_eq price.symm))

theorem withdraw_keeps_price (v : Shares.Virtual) (c : Context) (s s' : Omegyu.State)
    (a b : U256) (r o : Address)
    (ok : (IERC4626.withdraw.sig.implement (withdraw v)).call (a, r, o, ()) c s = .ok (b, s')) :
    Priced v c s (pay r a) := by
  obtain ⟨price, done⟩ := withdraw_pays v c s s' a b r o ok
  exact done.priced (Nat.le_of_eq price.symm)

theorem redeem_keeps_price (v : Shares.Virtual) (c : Context) (s s' : Omegyu.State)
    (a b : U256) (r o : Address)
    (ok : (IERC4626.redeem.sig.implement (redeem v)).call (b, r, o, ()) c s = .ok (a, s')) :
    Priced v c s (pay r a) := by
  obtain ⟨price, done⟩ := redeem_pays v c s s' a b r o ok
  exact done.priced ((v.inverse.assetsUp_le_iff b.toNat a.toNat (supply s).toNat
    (assets s).toNat).mpr (Nat.le_of_eq price))

theorem donate_keeps_price (v : Shares.Virtual) (c : Context) (s s' : Omegyu.State) (a : U256)
    (ok : (IDonation.donate.sig.implement donate).call (a, ()) c s = .ok ((), s')) :
    Priced v c s (collect c a) := by
  obtain ⟨asked, out, after, counted, _, same, _, _, _, answered, _, _⟩ := donate_counts c s s' a ok
  refine ⟨asked, out, after, answered, ?_⟩
  rw [PriceKept, counted, same]
  exact Nat.mul_le_mul_right _ (by omega)

/-- A deposit cannot fund a larger withdrawal at the resulting price. -/
theorem round_trip (v : Shares.Virtual) (c c' : Context) (s s' u u' : Omegyu.State)
    (paid taken minted burned : U256) (owner receiver : Address)
    (deposited : (IERC4626.deposit.sig.implement (deposit v)).call (paid, owner, ()) c s
      = .ok (minted, s'))
    (grown : (assets u).toNat = (assets s).toNat + paid.toNat)
    (issued : (supply u).toNat = (supply s).toNat + minted.toNat)
    (withdrawn : (IERC4626.withdraw.sig.implement (withdraw v)).call (taken, receiver, owner, ())
      c' u = .ok (burned, u')) (covered : burned.toNat ≤ minted.toNat) :
    taken.toNat ≤ paid.toNat := by
  have minted' := (deposit_mints v c s s' paid minted owner deposited).1
  have burned' := (withdraw_pays v c' u u' taken burned receiver owner withdrawn).1
  rw [grown, issued, minted'] at burned'
  exact v.round_trip _ _ _ _ (by rw [← burned', ← minted']; exact covered)

/-- The virtual balance bounds the cost of rounding after a donation. -/
theorem deposit_worth (v : Shares.Virtual) (c : Context) (s s' : Omegyu.State)
    (paid minted : U256) (r : Address)
    (deposited : (IERC4626.deposit.sig.implement (deposit v)).call (paid, r, ()) c s
      = .ok (minted, s')) :
    paid.toNat ≤ v.assetsDown minted.toNat ((assets s).toNat + paid.toNat)
        ((supply s).toNat + minted.toNat)
      + ((assets s).toNat + v.assets.toNat) / v.shares.toNat + 1 := by
  rw [(deposit_mints v c s s' paid minted r deposited).1]
  exact v.deposit_loss _ _ _

/-- A price no lower than the initial price bounds issuance. -/
def Bounded (s : Omegyu.State) : Prop :=
  (assets s).toNat ≤ cap.toNat ∧ (supply s).toNat ≤ (assets s).toNat * 1000000

theorem price_bounds (s t : Omegyu.State) (before : Bounded s) (kept : PriceKept virtual s t)
    (room : assets t ≤ cap) : Bounded t := by
  refine ⟨BitVec.le_def.mp room, ?_⟩
  change ((assets s).toNat + 1) * ((supply t).toNat + 1000000) ≤
    ((assets t).toNat + 1) * ((supply s).toNat + 1000000) at kept
  have rate : (supply s).toNat + 1000000 ≤ ((assets s).toNat + 1) * 1000000 := by
    have := before.2
    omega
  have bound := Nat.le_trans kept (Nat.mul_le_mul_left _ rate)
  rw [Nat.mul_left_comm] at bound
  have := Nat.le_of_mul_le_mul_left bound (Nat.succ_pos _)
  omega

/-- Even minting the entire remaining capacity leaves representable
virtual totals. This covers the wide quotient used by both limit views. -/
theorem room_fits (s : Omegyu.State) (bound : Bounded s) :
    (supply s).toNat + virtual.shares.toNat +
      virtual.sharesDown (cap - assets s).toNat (assets s).toNat (supply s).toNat < 2 ^ 256 ∧
    (assets s).toNat + virtual.assets.toNat < 2 ^ 256 := by
  obtain ⟨small, rate⟩ := bound
  have same : (cap - assets s).toNat = cap.toNat - (assets s).toNat := by bv_omega
  have max : (cap.toNat + 1) * 1000000 < 2 ^ 256 := by decide
  have top : (supply s).toNat + 1000000 ≤ 1000000 * ((assets s).toNat + 1) := by omega
  have charge := virtual.sharesDown_le (cap - assets s).toNat (assets s).toNat (supply s).toNat
  have limit := Nat.le_trans charge (Nat.mul_le_mul_left _ top)
  rw [← Nat.mul_assoc] at limit
  have upper := Nat.le_of_mul_le_mul_right limit (Nat.add_pos_right _ virtual.assetsPos)
  rw [show virtual.shares.toNat = 1000000 by rfl, show virtual.assets.toNat = 1 by rfl]
  omega

def available (s : Omegyu.State) : U256 :=
  BitVec.ofNat 256 (virtual.sharesDown (cap - assets s).toNat (assets s).toNat (supply s).toNat)

private theorem limits_of_quote {ι : Operand} (v : Shares.Virtual) (s : Omegyu.State)
    (c : Context) (r : Address) (amount : U256) (bound : Bounded s)
    (priced : (Shares.toSharesDown v (.var (cap - assets s)) (.var (assets s))
      (.var (supply s))).eval c = .ok amount) :
    (IERC4626.maxDeposit.sig.implement (ι := ι) (capacity v false)).call (r, ()) c s =
      .ok ((if r = 0 ∨ amount = 0 then (0 : U256) else cap - assets s), s) ∧
    (IERC4626.maxMint.sig.implement (ι := ι) (capacity v true)).call (r, ()) c s =
      .ok ((if r = 0 then (0 : U256) else amount), s) := by
  simp only [capacity, state, evm_simp]
  simp
  constructor
  · refine ⟨_, ⟨bound.1, rfl⟩, _, priced, ?_⟩
    by_cases h : r = 0
    · exact .inr ⟨.inl h, by simp [h]⟩
    by_cases z : amount = 0
    · exact .inr ⟨.inr ⟨h, z⟩, by simp [z]⟩
    exact .inl ⟨⟨h, z⟩, by
      rw [var_eval]
      split
      · rename_i bad
        exact False.elim (bad.elim h z)
      · rfl⟩
  · refine ⟨_, ⟨bound.1, rfl⟩, _, priced, ?_⟩
    by_cases h : r = 0
    · exact .inr ⟨.inl h, by simp [h]⟩
    by_cases z : amount = 0
    · exact .inr ⟨.inr ⟨h, z⟩, by simp [z]⟩
    exact .inl ⟨⟨h, z⟩, by
      rw [var_eval]
      split
      · exact absurd ‹_› h
      · rfl⟩

/-- No token call or approval is needed to compute the two inbound limits. -/
theorem limits {ι : Operand} (s : Omegyu.State) (c : Context) (r : Address) (bound : Bounded s) :
    (IERC4626.maxDeposit.sig.implement (ι := ι) (capacity virtual false)).call (r, ()) c s =
      .ok ((if r = 0 ∨ available s = 0 then (0 : U256) else cap - assets s), s) ∧
    (IERC4626.maxMint.sig.implement (ι := ι) (capacity virtual true)).call (r, ()) c s =
      .ok ((if r = 0 then (0 : U256) else available s), s) := by
  obtain ⟨enough, fitA⟩ := room_fits s bound
  have fitS := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) enough
  have fitR := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) enough
  have priced : (Shares.toSharesDown virtual (.var (cap - assets s))
      (.var (assets s)) (.var (supply s))).eval c = .ok (available s) := by
    rw [Shares.toSharesDown_eval virtual (var_eval c _) (var_eval c _) (var_eval c _),
      ite_eq_left ⟨fitS, fitA, fitR⟩]
    rfl
  exact limits_of_quote virtual s c r (available s) bound priced

private theorem exits_of_quote (v : Shares.Virtual) (s : Omegyu.State) (c : Context)
    (o : Address) (a : U256)
    (priced : (Shares.toAssetsDown v (.var (held s o)) (.var (assets s))
      (.var (supply s))).eval c = .ok a) :
    (IERC4626.maxWithdraw.sig.implement (impl v).maxWithdraw).call (o, ()) c s =
      .ok (a, s) ∧
    (IERC4626.maxRedeem.sig.implement (impl v).maxRedeem).call (o, ()) c s =
      .ok (held s o, s) := by
  constructor
  · simp only [impl, quote, state, evm_simp]
    exact ⟨_, priced, rfl⟩
  · simp only [impl, state, evm_simp]
    rfl

/-- All held shares may be redeemed. The withdrawable assets are their
floor value, which never exceeds the assets on hand. -/
theorem exit_limits (v : Shares.Virtual) (s : Omegyu.State) (c : Context) (o : Address)
    (one : v.assets.toNat = 1) (fitA : (assets s).toNat + v.assets.toNat < 2 ^ 256)
    (fitS : (supply s).toNat + v.shares.toNat < 2 ^ 256)
    (issued : (held s o).toNat ≤ (supply s).toNat) :
    ∃ a : U256, a.toNat = v.assetsDown (held s o).toNat (assets s).toNat (supply s).toNat ∧
      a.toNat ≤ (assets s).toNat ∧
      (IERC4626.maxWithdraw.sig.implement (impl v).maxWithdraw).call (o, ()) c s =
        .ok (a, s) ∧
      (IERC4626.maxRedeem.sig.implement (impl v).maxRedeem).call (o, ()) c s =
        .ok (held s o, s) := by
  let x := v.assetsDown (held s o).toNat (assets s).toNat (supply s).toNat
  have budget : x ≤ (assets s).toNat := by
    unfold x Shares.Virtual.assetsDown
    rw [one]
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (Nat.add_pos_right _ v.sharesPos),
      Nat.mul_comm ((assets s).toNat + 1)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt issued
      (Nat.lt_add_of_pos_right v.sharesPos)) (Nat.succ_pos _)
  have fit := Nat.lt_of_le_of_lt budget (assets s).isLt
  refine ⟨BitVec.ofNat 256 x, Nat.mod_eq_of_lt fit, ?_, ?_⟩
  · exact Nat.le_trans (Nat.mod_le _ _) budget
  · have priced := Shares.toAssetsDown_eval v (var_eval c (held s o))
      (var_eval c (assets s)) (var_eval c (supply s))
    rw [ite_eq_left ⟨fitA, fitS, fit⟩] at priced
    exact exits_of_quote v s c o _ priced

/-- The owner has already paid in shares when the asset gets control.
All mutating entries, including ERC-20 approvals and transfers, are locked. -/
theorem withdraw_no_reentry (c : Context) (s s' : Omegyu.State)
    (a b : U256) (r o : Address) (free : s.get Lock.default.place = false)
    (ok : ((IERC4626.withdraw.sig.implement (withdraw virtual)).around Lock.mutations).call
      (a, r, o, ()) c s = .ok (b, s')) :
    ∃ asked out after,
      c.oracle.respond c.toEnv ⟨underlying c, 0, pay r a⟩ asked = .ok (out, after) ∧
      (held asked o).toNat + b.toNat = (held s o).toNat ∧
      contract.All fun m => m.mutability ≠ .view → ∀ (args : Values m.params) (c' : Context),
        m.call args c' asked = .error (.error Lock.Error.Reentered.decl []) := by
  have writes : (IERC4626.withdraw.sig.implement (withdraw virtual)).mutability ≠ .view :=
    show Mutability.nonpayable ≠ Mutability.view by decide
  rw [Lock.holding_call Lock.default Lock.mutations rfl _ writes (a, r, o, ()) c s free] at ok
  cases inner : (IERC4626.withdraw.sig.implement (withdraw virtual)).call (a, r, o, ()) c
    (s.set Lock.default.place true) with
  | error failure =>
    rw [inner] at ok
    cases ok
  | ok result =>
    obtain ⟨got, mid⟩ := result
    rw [inner] at ok
    cases ok
    obtain ⟨_, asked, out, after, _, debited, _, _, _, _, transient, _, answered, _, _⟩ :=
      withdraw_pays virtual c _ mid a got r o inner
    refine ⟨asked, out, after, answered, ?_, ?_⟩
    · simpa [held_get, Lock.default, evm_simp] using debited
    · intro m installed changes args c'
      apply refused_while_held m installed changes args c' asked
      have locked : (s.set Lock.default.place true).get Lock.default.place = true := by
        simp [evm_simp]
      rw [← locked]
      exact State.read_transient_congr transient _ _ _

/-- Every installed body leaves the entry lock to the policy. -/
private theorem avoids (v : Shares.Virtual) :
    Every (fun m : Method Config => Fn.All (Stmt.Avoids Lock.default.region Lock.default.name)
      (m.body (V := Ty.denote))) (module v).methods := by
  repeat' first | exact Or.inl (show Region.persistent ≠ .transient by decide)
                | intro _ | constructor!

theorem isolated (v : Shares.Virtual) {o o' : Oracle} (c : Context)
    (keeps : o.Keeps c.self (Lock.Held Lock.default))
    (agree : o.AgreeOn o' c.self (Lock.Held Lock.default)) :
    (module v).All fun m => m.mutability ≠ .view →
      ∀ (args : Values m.params) (s : Omegyu.State), s.get Lock.default.place = false →
        (m.around Lock.mutations).call args (c.within o') s
          = (m.around Lock.mutations).call args (c.within o) s := by
  intro m installed writes args s free
  exact Lock.call_isolated Lock.default Lock.mutations rfl m writes
    ((avoids v).mem m installed) c keeps agree args s free

theorem isolated_in_world (w : World) (contracts : w.Contracts) (c : Context)
    (installed : w.code c.self = some contract.respond) (depth : Nat) {o' : Oracle}
    (agree : (w.oracle depth).AgreeOn o' c.self (Lock.Held Lock.default)) :
    (module virtual).All fun m => m.mutability ≠ .view →
      ∀ (args : Values m.params) (s : Omegyu.State), s.get Lock.default.place = false →
        (m.around Lock.mutations).call args (c.within o') s
          = (m.around Lock.mutations).call args (c.within (w.oracle depth)) s := by
  have keeps : contract.All fun m => m.Keeps (Lock.Held Lock.default) :=
    Contract.all_around fun m _ => Lock.mutations_keeps Lock.default m
  exact isolated virtual c (Lock.world_keeps Lock.default w contracts installed keeps depth) agree

end Omegyu.Std.Vault
