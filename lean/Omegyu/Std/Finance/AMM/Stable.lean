import Omegyu.Std.Math

/-!
# Two-asset StableSwap

A solver supplies the ceiling of the pre-trade invariant and the
output. Four comparisons check the certificate against the live
reserves. Neither the solver nor the caller chooses the price.
-/

namespace Omegyu.Std.AMM.Stable

open Dsl

inductive Error where
  | InvalidDepth
  | InvalidOutput
  deriving Errors

/-- Compare the two sides of the cubic at depth d, with n = 4A.
The subtracted factor is clamped at zero. For positive d a negative
factor always lies strictly below d³. -/
def compareAt (upper : Bool) : Action [U256, U256, U256, U256] Bool := fun n x y d => do
  let area ← x * y * 4
  let amplified ← (x + y) * n
  let offset ← (n - 1) * d
  let margin ← (if offset ≤ amplified then amplified - offset else 0)
  let square ← d * d
  (if upper then Math.mulLe area margin square d else Math.mulLe square d area margin)

/-- Charge four basis points on normalized input. The second check
on each side rules out padding the depth or shorting the user. -/
def verify : Action [U256, U256, U256, U256, U256, U256, U256, U256] Unit :=
    fun amp scaleIn scaleOut input x y d output => do
  let n ← amp * 4
  let u ← x * scaleIn
  let v ← y * scaleOut
  let previous ← d - 1
  require (← compareAt true n u v d) else Error.revert .InvalidDepth
  require !(← compareAt true n u v previous) else Error.revert .InvalidDepth
  let added ← input * scaleIn
  let next ← u + Math.mulDiv added 9996 10000
  let left ← (y - output) * scaleOut
  let less ← left - scaleOut
  require (← compareAt false n next left d) else Error.revert .InvalidOutput
  require !(← compareAt false n next less d) else Error.revert .InvalidOutput

end Omegyu.Std.AMM.Stable
