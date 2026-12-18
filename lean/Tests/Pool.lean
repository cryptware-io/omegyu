import Omegyu.Std.Finance.AMM.Law
import Omegyu.Std.Finance.AMM.Stable.Solver
import Omegyu.Std.ERC.Token
import Omegyu.Check
import Tests.Unit

/-! # The installed pool trading with two deployed tokens -/

namespace Tests.Pool

open Omegyu Omegyu.Check Omegyu.Std Omegyu.Std.AMM

def x : Address := 0x1aa
def y : Address := 0x1bb
def pool : Address := 0x1cc
def lp : Address := 0xa11ce
def trader : Address := 0xb0b

def after (n : Net) (who target : Address) (sig : Sig) (args : Values sig.params)
    (words : List U256 := []) : Except String Net := do
  let (n, status) ← n.call who target sig args
  expect sig.name status (.returned (wordBytes words))
  return n

def provisioned (p : Curve) : Except String Net := do
  let mut n := Net.new { timestamp := 100 }
  for a in [x, y] do
    n ← n.deploy Token.contract lp a (10000000, ())
    n ← after n lp a IERC20.transfer.sig (trader, 1000000, ()) [1]
    n ← after n lp a IERC20.approve.sig (pool, BitVec.allOnes 256, ()) [1]
    n ← after n trader a IERC20.approve.sig (pool, BitVec.allOnes 256, ()) [1]
  n.deploy AMM.contract lp pool (toVal (Pair.mk x y p), ())

def scenario : Test :=
  { name := "pool seed, LP transfer, swaps, slippage, rounding, deadline and final exit"
    check := do
      let n ← provisioned Curve.product.val
      let seedArgs : Values IPool.seed.sig.params := (1000000, 3000000, 100, ())
      let n ← after n lp pool IPool.seed.sig seedArgs
      let (_, again) ← n.call trader pool IPool.seed.sig seedArgs
      expect "second seed" again (.reverted (Failure.error Error.Initialized.decl []).data)
      let (_, late) ← n.call trader pool IPool.swapXForY.sig (10000, 1, 99, toVal Certificate.product, ())
      expect "late swap" late (.reverted (Failure.error Deadline.Error.Expired.decl []).data)
      let (_, low) ← n.call trader pool IPool.swapXForY.sig (10000, 29615, 100, toVal Certificate.product, ())
      expect "slippage" low (.reverted (Failure.error Error.Slippage.decl []).data)
      let n ← after n trader pool IPool.swapXForY.sig (10000, 29614, 100, toVal Certificate.product, ()) [29614]
      let n ← after n trader pool IPool.swapYForX.sig (10000, 3378, 100, toVal Certificate.product, ()) [3378]
      let n ← after n lp pool IPool.reserveX.sig () [1006622]
      let n ← after n lp pool IPool.reserveY.sig () [2980386]
      let l := initialShares / 4
      let (_, low) ← n.call trader pool IPool.joinPool.sig (l, 251655, 745097, 100, ())
      expect "round up" low (.reverted (Failure.error Error.Slippage.decl []).data)
      let n ← after n trader pool IPool.joinPool.sig (l, 251656, 745097, 100, ())
      let n ← after n lp pool IERC20.totalSupply.sig () [initialShares + l]
      let n ← after n trader pool IPool.exitPool.sig (l, 251655, 745096, 100, ())
      let n ← after n trader pool IPool.reserveX.sig () [1006623]
      let n ← after n trader pool IPool.reserveY.sig () [2980387]
      let n ← after n lp pool IERC20.transfer.sig (trader, initialShares, ()) [1]
      let n ← after n trader pool IPool.exitPool.sig (initialShares, 1006623, 2980387, 100, ())
      let n ← after n lp pool IERC20.totalSupply.sig () [0]
      for token in [x, y] do
        discard <| after n lp token IERC20.balanceOf.sig (pool, ()) [0] }

def amplified : Test :=
  { name := "StableSwap certificates, both directions, stale quotes and final exit"
    check := do
      let n ← provisioned ⟨100, 1, 1⟩
      let n ← after n lp pool IPool.seed.sig (1000000, 1000000, 100, ())
      let some q := Stable.solve 100 1 1 10000 1000000 1000000 | throw "pricing"
      let swapArgs (d out : U256) : Values IPool.swapXForY.sig.params :=
        (10000, q.output, 100, (d, out, ()), ())
      let (_, over) ← n.call trader pool IPool.swapXForY.sig (swapArgs q.depth (q.output + 1))
      expect "excess output" over (.reverted (Failure.error Stable.Error.InvalidOutput.decl []).data)
      let trade := swapArgs q.depth q.output
      let n ← after n trader pool IPool.swapXForY.sig trade [q.output]
      let (_, stale) ← n.call trader pool IPool.swapXForY.sig trade
      expect "old depth" stale (.reverted (Failure.error Stable.Error.InvalidDepth.decl []).data)
      let left := 1000000 - q.output.toNat
      let some r := Stable.solve 100 1 1 5000 left 1010000 | throw "reverse pricing"
      let n ← after n trader pool IPool.swapYForX.sig
        (5000, r.output, 100, (r.depth, r.output, ()), ()) [r.output]
      let n ← after n lp pool IPool.reserveX.sig () [1010000 - r.output]
      let n ← after n lp pool IPool.reserveY.sig () [1005000 - q.output]
      let n ← after n lp pool IPool.exitPool.sig (initialShares, 1, 1, 100, ())
      for token in [x, y] do
        discard <| after n lp token IERC20.balanceOf.sig (pool, ()) [0] }

end Tests.Pool
