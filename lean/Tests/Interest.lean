import Omegyu.Std.Finance.Interest.Kink.Law
import Omegyu.Std.Finance.Shares.Exchange.Law
import Tests.Unit

/-! # Market rate and share conversion boundary cases -/

namespace Tests.Interest

open Omegyu Omegyu.Std Omegyu.Std.Interest

def curve : Kink := ⟨100000000, 800000000000000000, 2000000000, 50000000000⟩

private def admitted (p : Kink) : Bool :=
  match (Kink.validate (ι := .unit) (.var (toVal p))).toUnit.run default {} with
  | .ok _ => true
  | .error _ => false

private def rate (s d : U256) : Option U256 :=
  match (Kink.rate (ι := .unit) (.var (toVal curve)) (.var s) (.var d)).toStmt.run default {} with
  | .ok (r, _) => some r
  | .error _ => none

def rates : Test := {
  name := "interest curve validation, empty, kink, saturation and wide utilization"
  check := do
    unless curve.checked?.isSome && admitted curve do throw "rejected valid curve"
    for invalid in [{ curve with target := 0 }, { curve with target := wad },
        { curve with jump := curve.slope }, { curve with base := BitVec.allOnes 256 }] do
      if invalid.checked?.isSome || admitted invalid then throw "accepted invalid curve"
    for (s, d, expected) in [(0, 0, 100000000), (100, 79, 1680000000), (100, 80, 1700000000),
        (100, 81, 2200000000), (100, 100, 11700000000),
        (BitVec.allOnes 256, BitVec.allOnes 256, 11700000000)] do
      unless rate s d == some expected do throw s!"wrong rate at {d} of {s}"
    unless rate 100 101 == none do throw "over-utilization"
    let amount (r t : U256) := match
        (earned (ι := .unit) (.var wad) (.var r) (.var t)).toStmt.run default {} with
      | .ok (x, _) => some x
      | .error _ => none
    unless amount 1000000000000000 100 == some 105166666666666666 &&
        amount 0 100 == some 0 && amount 100 0 == some 0 &&
        amount (BitVec.allOnes 256) 2 == none do throw "compounding" }

def conversions : Test := {
  name := "asset and share requests, both rounding directions and refused dust"
  check := do
    let quote (f : Shares.Flow) (a b : U256) := match
        (Shares.exchange (ι := .unit) .standard f (.var a) (.var b) (.var 2) (.var 0)).toStmt.run
          default {} with
      | .ok ((x, y, _), _) => some (x, y)
      | .error _ => none
    unless quote .pay 1 0 == some (1, 333333) && quote .receive 1 0 == some (1, 333334) &&
        quote .pay 0 500000 == some (2, 500000) && quote .receive 0 500000 == some (1, 500000) &&
        quote .pay 1 1 == none && quote .receive 0 0 == none && quote .receive 0 1 == none do
      throw "exchange"
    let debt (f : Shares.Flow) (a b A S : U256) := match
        (Shares.debt (ι := .unit) .standard f (.var a) (.var b) (.var A) (.var S)).toStmt.run
          default {} with
      | .ok ((x, y, _), _) => some (x, y)
      | .error _ => none
    unless debt .receive 1 0 0 0 == some (1, 1000000) &&
        debt .pay 0 1000000 10 1000000 == some (10, 1000000) &&
        debt .pay 0 1 2 3 == some (1, 1) && debt .receive 1 0 2 3 == some (1, 2) &&
        debt .pay 1 0 0 1 == none && debt .receive 1 0 1 0 == none do
      throw "debt shares" }

end Tests.Interest
