import Omegyu.Std.Finance.Interest

/-!
# A two-slope utilization curve

All quantities have 18 decimals. Rates are per second. Each slope is a
change of rate per whole unit of utilization. The curve is fixed by the market at creation.
-/

namespace Omegyu.Std.Interest

open Dsl

structure Kink where
  base : U256
  target : U256
  slope : U256
  jump : U256
  deriving Value

namespace Kink

/-- A unit of utilization is the entire supplied balance. -/
def utilization (supplied borrowed : Nat) : Nat := borrowed * 10 ^ 18 / supplied

def quote (p : Kink) (u : Nat) : Nat :=
  p.base.toNat + min u p.target.toNat * p.slope.toNat / 10 ^ 18 +
    (u - p.target.toNat) * p.jump.toNat / 10 ^ 18

def Valid (p : Kink) : Prop :=
  0 < p.target.toNat ∧ p.target.toNat < 10 ^ 18 ∧ p.slope.toNat < p.jump.toNat ∧
    p.quote (10 ^ 18) < 2 ^ 256

instance (p : Kink) : Decidable p.Valid := by unfold Valid; infer_instance

def checked? (p : Kink) : Option {curve : Kink // curve.Valid} :=
  if valid : p.Valid then some ⟨p, valid⟩ else none

inductive Error where
  | InvalidCurve
  | InsufficientLiquidity
  deriving Errors

/-- One rounding per segment. The two pieces have the same value at
the target. Both products use a double-width intermediate. -/
def atUsage : Formula [Kink, U256] U256 := fun p usage =>
  let low := if usage ≤ p.target then usage else p.target
  p.base + Math.mulDiv low p.slope wad +
    Math.mulDiv (usage - low) p.jump wad

/-- Validate the break point and slopes and check representability
at the maximum utilization. -/
def validate : Action [Kink] Unit := fun p => do
  require 0 < p.target && p.target < wad && p.slope < p.jump else
    Error.revert .InvalidCurve
  let _ ← atUsage p wad
  return ()

def rate : Action [Kink, U256, U256] U256 := fun p supplied borrowed => do
  require borrowed ≤ supplied else Error.revert .InsufficientLiquidity
  let usage ← (if supplied == 0 then 0 else Math.mulDiv borrowed wad supplied)
  atUsage p usage

end Kink
end Omegyu.Std.Interest
