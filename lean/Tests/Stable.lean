import Omegyu.Std.Finance.AMM.Stable.Law
import Omegyu.Std.Finance.AMM.Stable.Solver
import Tests.Unit

/-! # StableSwap solver and verification boundaries -/

namespace Tests.Stable

open Omegyu Omegyu.Std.AMM.Stable

private def accepts (a sx sy input x y d out : U256) : Bool :=
  match (verify (ι := .unit) (.var a) (.var sx) (.var sy) (.var input) (.var x) (.var y)
      (.var d) (.var out)).toUnit.run default {} with
  | .ok _ => true
  | .error _ => false

def scenario : Test := {
  name := "certified StableSwap pricing, mixed decimals, imbalance and false certificates"
  check := do
    let unit := 10 ^ 12
    let samples : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
      [(100, 1, 1, 10000, 1000000, 1000000), (1, 1, 1, 500000, 100, 2000000),
       (20, 1, 1, 100000, 510000, 370000), (100, unit, 1, 10000, 1000000, 10 ^ 18),
       (100, 1, unit, 10 ^ 16, 10 ^ 18, 1000000), (500, 1, 1, 10 ^ 30, 10 ^ 35, 10 ^ 35)]
    for (a, sx, sy, input, x, y) in samples do
      let some q := solve a sx sy input x y | throw "solver failed"
      let checkQuote := accepts (BitVec.ofNat 256 a) (BitVec.ofNat 256 sx) (BitVec.ofNat 256 sy)
        (BitVec.ofNat 256 input) (BitVec.ofNat 256 x) (BitVec.ofNat 256 y)
      unless checkQuote q.depth q.output do throw "valid quote rejected"
      let d := q.depth
      let z := q.output
      for (depth, out) in [(d - 1, z), (d + 1, z), (d, z - 1), (d, z + 1), (0, z)] do
        if checkQuote depth out then throw "false quote accepted"
    let some q := solve 100 1 1 10000 1000000 1000000 | throw "no quote"
    unless q.depth == 2000000 && q.output == 9995 do throw "unexpected balanced quote"
    if (solve 100 1 1 0 1000 1000).isSome then throw "zero input"
    if (solve 100 1 1 1000 0 1000).isSome then throw "empty market"
    if accepts 1 1 1 10 1 2 (BitVec.allOnes 256) 1 then throw "overflow" }

end Tests.Stable
