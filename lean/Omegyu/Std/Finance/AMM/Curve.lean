import Omegyu.Std.Finance.AMM.Stable

/-! # Immutable pool identities and the two pricing rules -/

namespace Omegyu.Std.AMM

open Dsl

structure Curve where
  amplification : U256
  scaleX : U256
  scaleY : U256
  deriving Value

/-- A zero certificate requests the product formula. Stable pools
require both boundaries returned by the solver. -/
structure Certificate where
  depth : U256
  output : U256
  deriving Value

def Certificate.product : Certificate := ⟨0, 0⟩

structure Pair where
  tokenX : Address
  tokenY : Address
  curve : Curve
  deriving Value

inductive Error where
  | InvalidPair
  | InvalidCurve
  | InvalidCertificate
  | Initialized
  | Empty
  | Dust
  | ReserveLimit
  | Slippage
  deriving Errors

inductive Side where
  | x
  | y

def Side.other : Side → Side
  | .x => .y
  | .y => .x

def Side.token {V} (side : Side) (p : Pair.Expr V) : Expr V .address :=
  match side with
  | .x => p.tokenX
  | .y => p.tokenY

def Side.scale {V} (side : Side) (p : Curve.Expr V) : Expr V .u256 :=
  match side with
  | .x => p.scaleX
  | .y => p.scaleY

def Curve.scale (curve : Curve) : Side → U256
  | .x => curve.scaleX
  | .y => curve.scaleY

/-- Product swaps scale the denominator by 1000. Stable swaps square
the sum of two normalized reserves and multiply that sum by 4A. -/
def cap : U256 := BitVec.ofNat 256 ((2 ^ 256 - 1) / 1000)
def stableCap : U256 := BitVec.ofNat 256 (2 ^ 127 - 1)
def maxAmp : U256 := BitVec.ofNat 256 (2 ^ 126 - 1)

namespace Curve

/-- One token is the accounting unit. A common factor would give the
same pair multiple identities and change the size of a rounding tick. -/
def Valid (p : Curve) : Prop :=
  p.amplification ≤ maxAmp ∧
  (0 < p.scaleX ∧ p.scaleX ≤ stableCap) ∧ (0 < p.scaleY ∧ p.scaleY ≤ stableCap) ∧
  (p.scaleX = 1 ∨ p.scaleY = 1) ∧ (p.amplification = 0 → p.scaleX = 1 ∧ p.scaleY = 1)

instance (p : Curve) : Decidable p.Valid := by unfold Valid; infer_instance

def checked? (p : Curve) : Option {curve : Curve // curve.Valid} :=
  if ok : p.Valid then some ⟨p, ok⟩ else none

def product : {curve : Curve // curve.Valid} := ⟨⟨0, 1, 1⟩, by decide +kernel⟩

def validate : Action [Curve] Unit := fun p => do
  require p.amplification ≤ maxAmp else Error.revert .InvalidCurve
  require 0 < p.scaleX && p.scaleX ≤ stableCap else Error.revert .InvalidCurve
  require 0 < p.scaleY && p.scaleY ≤ stableCap else Error.revert .InvalidCurve
  require p.scaleX == 1 || p.scaleY == 1 else Error.revert .InvalidCurve
  require p.amplification != 0 || (p.scaleX == 1 && p.scaleY == 1) else Error.revert .InvalidCurve

end Curve

def checkSize (side : Side) : Action.Given Pair [U256] Unit := fun amount => do
  require amount ≤ cap else Error.revert .ReserveLimit
  let p ← immutable
  require p.curve.amplification == 0 || amount * side.scale p.curve ≤ stableCap else
    Error.revert .ReserveLimit

def productQuote : Action [U256, U256, U256] U256 := fun input x y => do
  let adjusted ← input * 997
  let denominator ← x * 1000 + adjusted
  return Math.mulDiv adjusted y denominator

def quote (side : Side) : Action.Given Pair [U256, U256, U256, Certificate] U256 :=
    fun input x y proof => do
  let p ← immutable
  let amp ← p.curve.amplification
  if amp == 0 then
    require proof.depth == 0 && proof.output == 0 else Error.revert .InvalidCertificate
    productQuote input x y
  else
    let sx ← side.scale p.curve
    let sy ← side.other.scale p.curve
    let d ← proof.depth
    let out ← proof.output
    Stable.verify amp sx sy input x y d out
    return out

end Omegyu.Std.AMM
