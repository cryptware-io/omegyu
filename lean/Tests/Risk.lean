import Omegyu.Std.Finance.Lending.Risk.Law
import Tests.Unit

/-! # The health boundary and both directions of a liquidation quote -/

namespace Tests.Risk

open Omegyu Omegyu.Std.Lending.Risk

private def allowed (liquidating : Bool) (price liability : U256) : Bool :=
  match (check (ι := .unit) liquidating (.var 100) (.var price) (.var 800000000000000000)
      (.var liability)).toUnit.run default {} with
  | .ok _ => true
  | .error _ => false

private def sale (x y : U256) : Option (U256 × U256) :=
  match (auction (ι := .unit) (.var x) (.var y) (.var scale) (.var 1100000000000000000)
      (.var 500) (.var 1000)).toStmt.run default {} with
  | .ok ((seized, shares, _), _) => some (seized, shares)
  | .error _ => none

private def after (paid shares : U256) : Option U256 :=
  match (remaining (ι := .unit) (.var 10) (.var paid) (.var shares)).toStmt.run default {} with
  | .ok (left, _) => some left
  | .error _ => none

def scenario : Test := {
  name := "LLTV, liquidation amounts, bonus cap and last base unit of debt"
  check := do
    unless allowed false scale 80 && !allowed true scale 80 && !allowed false scale 81 &&
        allowed true scale 81 && !allowed true 0 90 do throw "health"
    let factor (lltv : U256) :=
      match (incentive (ι := .unit) (.var lltv)).toStmt.run default {} with
      | .ok (x, _) => some x
      | .error _ => none
    unless factor 500000000000000000 == some maximum &&
        factor 800000000000000000 == some 1063829787234042553 do throw "incentive"
    unless sale 0 201 == some (110, 201) && sale 111 0 == some (111, 202) &&
        sale 0 1 == none && sale 0 0 == none && sale 1 1 == none do throw "auction"
    unless after 9 0 == none && after 10 0 == some 0 && after 10 1 == some 1 &&
        after 4 2 == some 6 && after 11 0 == none do throw "remaining debt" }

end Tests.Risk
