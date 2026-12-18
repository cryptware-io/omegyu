import Omegyu.Std.Math

/-!
# Per-second rates and accrued interest

Rates and factors have eighteen decimals. Use the first three nonconstant
terms of the exponential series, rounding down each term separately as
in Morpho Blue. Every intermediate product that is divided uses 512 bits.
-/

namespace Omegyu.Std.Interest

open Dsl

def wad : U256 := 1000000000000000000

def compounded : Action [U256, U256] U256 := fun rate elapsed => do
  let first ← rate * elapsed
  let second ← Math.mulDiv first first 2000000000000000000
  let third ← Math.mulDiv second first 3000000000000000000
  first + second + third

def earned : Action [U256, U256, U256] U256 := fun debt rate elapsed => do
  let factor ← compounded rate elapsed
  Math.mulDiv debt factor wad

end Omegyu.Std.Interest
