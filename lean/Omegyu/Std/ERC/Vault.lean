import Omegyu.Dsl.Budgets
import Omegyu.Compile.Resources.LinkedLimits
import Omegyu.Std.ERC.Token.Provider
import Omegyu.Std.ERC.ERC20
import Omegyu.Std.Security.Lock
import Omegyu.Std.Finance.Shares
import Omegyu.Std.Finance.Settlement

/-!
# A single-asset ERC-4626 vault

The vault itself is the ERC-20 share token. Only a deposit or an exact
share mint issues shares. An exit by someone other than the owner spends
the owner's allowance in shares. Accounted assets include explicit donations
and exclude unsolicited transfers. The asset must transfer the exact amount,
report decimals at deployment and keep balances stable between transfers.

One virtual asset backs a million virtual shares. The asset cap keeps the
virtual totals representable even at the initial, highest shares-per-asset
rate. Positive deposits that would buy nothing are refused. Each method
updates the entire account before handing control to the asset. Callbacks
can query the price but cannot change balances, allowances or accounting.
-/

namespace Omegyu.Std.Vault

open Omegyu Omegyu.Dsl Omegyu.Std

structure IDonation where
  donate (assets : U256) : Call Unit
  deriving Interface

structure State where
  token : ERC20.State
  totalAssets : U256
  deriving Storable

structure Config where
  asset : Address
  decimals : U8
  deriving Value

inductive Event where
  | Donated (sender : Indexed Address) (assets : U256)
  deriving Events

inductive Error where
  | CapacityExceeded
  | ZeroShares
  deriving Errors

def virtual : Shares.Virtual := .standard

/-- Largest whole-asset limit that leaves space for both virtual
balances at the initial exchange rate. -/
def cap : U256 := BitVec.ofNat 256 ((2 ^ 256 - 1) / virtual.shares.toNat - 1)

def state : StoreOf State := Store.root _

def init : Constructor [Address] Config := fun asset => do
  let decimals ← (IERC20Metadata.Handle.mk asset).decimals
  return .mk asset (decimals + 6)

def asset : Action.Given Config [] Address := do
  let c ← immutable
  return c.asset

def metadata : IERC20Metadata.Impl.Given Config where
  name := pure (text "Vault Share")
  symbol := pure (text "vAST")
  decimals := do
    let c ← immutable
    return c.decimals

/-- Issue shares only against a successful payment by the caller. -/
def enter : Action.Given Config [U256, U256, Address] Unit := fun assets shares receiver => do
  require assets == 0 || 0 < shares else Error.revert .ZeroShares
  let next ← (← state.totalAssets.load) + assets
  require next ≤ cap else Error.revert .CapacityExceeded
  state.totalAssets ≔ next
  ERC20.mint state.token receiver shares
  Settlement.collect (← asset) assets
  IERC4626.Event.emit (.Deposit caller receiver assets shares)

/-- Charge the owner in shares, paying the designated receiver in assets. -/
def exit : Action.Given Config [U256, U256, Address, Address] Unit :=
    fun assets shares receiver owner => do
  if caller != owner then ERC20.spend state.token owner caller shares
  ERC20.burn state.token owner shares
  state.totalAssets -= assets
  Settlement.pay .contract (← asset) receiver assets
  IERC4626.Event.emit (.Withdraw caller receiver owner assets shares)

/-- An explicit contribution to existing holders, without share issuance. -/
def donate : IDonation.donate.Handler.Given Config := fun assets => do
  let next ← (← state.totalAssets.load) + assets
  require next ≤ cap else Error.revert .CapacityExceeded
  state.totalAssets ≔ next
  Settlement.collect (← asset) assets
  Event.emit (.Donated caller assets)

abbrev Conversion := Formula [U256, U256, U256] U256

/-- Each preview and its corresponding execution use the same quote. -/
def quote (convert : Conversion) : Action [U256] U256 := fun amount => do
  convert amount (← state.totalAssets.load) (← state.token.totalSupply.load)

def deposit (v : Shares.Virtual) : IERC4626.deposit.Handler.Given Config :=
    fun assets receiver => do
  let shares ← quote (Shares.toSharesDown v) assets
  enter assets shares receiver
  return shares

def mint (v : Shares.Virtual) : IERC4626.mint.Handler.Given Config := fun shares receiver => do
  let assets ← quote (Shares.toAssetsUp v) shares
  enter assets shares receiver
  return assets

def withdraw (v : Shares.Virtual) : IERC4626.withdraw.Handler.Given Config :=
    fun assets receiver owner => do
  let shares ← quote (Shares.toSharesUp v) assets
  exit assets shares receiver owner
  return shares

def redeem (v : Shares.Virtual) : IERC4626.redeem.Handler.Given Config :=
    fun shares receiver owner => do
  let assets ← quote (Shares.toAssetsDown v) shares
  exit assets shares receiver owner
  return assets

def capacity (v : Shares.Virtual) (inShares : Bool) : Action [Address] U256 := fun receiver => do
  let total ← state.totalAssets.load
  let room ← cap - total
  let shares ← Shares.toSharesDown v room total (← state.token.totalSupply.load)
  return if receiver == 0 || shares == 0 then 0 else if inShares then shares else room

def impl (v : Shares.Virtual) : IERC4626.Impl.Given Config where
  asset := asset
  totalAssets := state.totalAssets.load
  convertToAssets := quote (Shares.toAssetsDown v)
  convertToShares := quote (Shares.toSharesDown v)
  previewDeposit := quote (Shares.toSharesDown v)
  previewMint := quote (Shares.toAssetsUp v)
  previewWithdraw := quote (Shares.toSharesUp v)
  previewRedeem := quote (Shares.toAssetsDown v)
  maxDeposit := capacity v false
  maxMint := capacity v true
  maxWithdraw owner := do quote (Shares.toAssetsDown v) (← state.token.balances[owner].load)
  maxRedeem owner := state.token.balances[owner].load
  deposit := deposit v
  mint := mint v
  withdraw := withdraw v
  redeem := redeem v

def shares : Module Config := ERC20.module state.token ++ metadata.module

def module (v : Shares.Virtual) : Module Config :=
  shares ++ (impl v).module ++ IDonation.Impl.Given.module { donate }

def contract : RestrictedContract :=
  (module virtual).deployed "Vault" init
    |>.around Lock.mutations
    |>.restrict (fun cfg => .methods cfg.asset [IERC20.transferFrom.sig, IERC20.transfer.sig])
      (init := fun (asset, _) _ => .methods asset [IERC20Metadata.decimals.sig])

open Compile Evm.Gas

namespace Pricing

abbrev Release (c : Contract) := Certified c [] .prague 1024 true

/-- Which asset operation pays for each route. The inventory law below
checks this policy against every installed handler. -/
inductive Payment where
  | collect
  | send
  | none
  deriving DecidableEq

def operation (s : Sig) : Payment :=
  if s ∈ [IERC4626.deposit.sig, IERC4626.mint.sig, IDonation.donate.sig] then .collect
  else if s ∈ [IERC4626.withdraw.sig, IERC4626.redeem.sig] then .send
  else .none

def Payment.methods : Payment → List (Option Sig)
  | .collect => [some IERC20.transferFrom.sig]
  | .send => [some IERC20.transfer.sig]
  | .none => []

structure Asset (asset : Address) where
  token : Certified Token.contract Token.limits .prague 1024 true
  collect : (Token.provider asset token).Method IERC20.transferFrom.sig
  send : (Token.provider asset token).Method IERC20.transfer.sig

def Asset.provider {asset : Address} (p : Asset asset) : Provider .prague :=
  Token.provider asset p.token

def Asset.bind {asset : Address} (p : Asset asset) (sig : Sig) : Option (Dependency .prague) :=
  match operation sig with
  | .collect => some p.collect.dependency
  | .send => some p.send.dependency
  | .none => none

end Pricing

/-- The token has 18 decimals and the vault uses six extra share decimals. -/
structure Pricing (asset : Address) (limits : List MethodLimit := []) where
  payments : Pricing.Asset asset
  vault : Pricing.Release contract
  table : Linked (vault.endpoint (asset, 24, ())) payments.bind limits

open Pricing in
def certifyWithToken (asset : Address) (limits : List MethodLimit := []) :
    Except String (Pricing asset limits) := do
  let token ← Token.certified
  let vault ← contract.certify
  let provider := Token.provider asset token
  let collect ← provider.method IERC20.transferFrom.sig
  let send ← provider.method IERC20.transfer.sig
  let payments : Asset asset := ⟨token, collect, send⟩
  let table ← (vault.endpoint (asset, 24, ())).certifyLinks payments.bind limits
  return ⟨payments, vault, table⟩

def budgets (asset : Address) := certifyWithToken asset [
  .method IERC4626.deposit.sig (.total 147_000),
  .method IERC4626.withdraw.sig (.total 148_000) ]

def certified := certify_links budgets 0x1234

end Omegyu.Std.Vault
