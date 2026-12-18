import Omegyu.Std.Math

/-!
# Shares of a pool of assets

Conversions between assets and the shares of a pool that holds them, with
the rounding direction in the name and virtual balances: the pool is priced
as if it held `Virtual.assets` more assets against `Virtual.shares` more
shares.  The virtual balances set the price of the first share, keep every
conversion defined in an empty pool, and bound what rounding can take from
a deposit (`Virtual.deposit_loss`), which is what makes raising the price
before another's deposit unprofitable.

A pool rounds against whoever acts: it mints `toSharesDown` for assets
paid in, burns `toSharesUp` for assets paid out, charges `toAssetsUp` when minting exact shares,
and pays `toAssetsDown` for shares burned.  `Shares/Law.lean` states what each computes and what
the directions guarantee.

Products go through 512 bits (`Math.mulDiv`), so no conversion wraps: one
whose result or whose total with its virtual balance does not fit a word
fails with Solidity's overflow panic (`0x11`).
-/

namespace Omegyu.Std.Shares

open Dsl

/-- The virtual balances of a pool, both positive. -/
structure Virtual where
  /-- The shares counted beside those in existence. -/
  shares : U256
  /-- The assets counted beside those held. -/
  assets : U256
  sharesPos : 0 < shares.toNat
  assetsPos : 0 < assets.toNat

/-- A million virtual shares against one virtual asset: the first asset
paid in mints a million shares. -/
def Virtual.standard : Virtual := ⟨1000000, 1, by decide, by decide⟩

namespace Virtual

variable (v : Virtual)

/-- The shares for `assets`, rounded down, as a number. -/
def sharesDown (assets totalAssets totalShares : Nat) : Nat :=
  assets * (totalShares + v.shares.toNat) / (totalAssets + v.assets.toNat)

/-- The shares for `assets`, rounded up, as a number. -/
def sharesUp (assets totalAssets totalShares : Nat) : Nat :=
  (assets * (totalShares + v.shares.toNat) + (totalAssets + v.assets.toNat - 1))
    / (totalAssets + v.assets.toNat)

/-- The assets for `shares`, rounded down, as a number. -/
def assetsDown (shares totalAssets totalShares : Nat) : Nat :=
  shares * (totalAssets + v.assets.toNat) / (totalShares + v.shares.toNat)

/-- Swap the units to reuse the same rounding and overflow rules. -/
def inverse : Virtual := ⟨v.assets, v.shares, v.assetsPos, v.sharesPos⟩

/-- Assets required for an exact issuance, rounded up. -/
def assetsUp (shares totalAssets totalShares : Nat) : Nat :=
  v.inverse.sharesUp shares totalShares totalAssets

end Virtual

variable {V : Ty → Type}

/-- The shares for `assets`, rounded down: what a pool mints for assets
paid in. -/
def toSharesDown (v : Virtual) (assets totalAssets totalShares : Expr V .u256) : Expr V .u256 :=
  Math.mulDiv assets (totalShares + v.shares) (totalAssets + v.assets)

/-- The shares for `assets`, rounded up: what a pool burns for assets paid
out. -/
def toSharesUp (v : Virtual) (assets totalAssets totalShares : Expr V .u256) : Expr V .u256 :=
  Math.mulDivUp assets (totalShares + v.shares) (totalAssets + v.assets)

/-- The assets for `shares`, rounded down: what a pool pays for shares
burned. -/
def toAssetsDown (v : Virtual) (shares totalAssets totalShares : Expr V .u256) : Expr V .u256 :=
  Math.mulDiv shares (totalAssets + v.assets) (totalShares + v.shares)

/-- Assets to collect when minting exactly `shares`. -/
def toAssetsUp (v : Virtual) (shares totalAssets totalShares : Expr V .u256) : Expr V .u256 :=
  toSharesUp v.inverse shares totalShares totalAssets

end Omegyu.Std.Shares
