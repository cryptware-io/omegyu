import Omegyu.Dsl.Budgets
import Omegyu.Std.Finance.AMM.Curve
import Omegyu.Std.Security.Deadline
import Omegyu.Std.ERC.ERC20
import Omegyu.Std.Security.Lock
import Omegyu.Std.Finance.Settlement

/-!
# Constant-product and StableSwap pools with transferable liquidity

Each pool binds its curve and two ordered assets at creation. A trade
retains the full input fee for the LPs. The initial provider sets both quantities. Later providers specify
exact shares with maximum inputs or minimum outputs. A final exit
returns both accounted reserves. Direct donations are never priced.
-/

namespace Omegyu.Std.AMM

open Dsl

structure IPool where
  pair : View Pair
  reserveX : View U256
  reserveY : View U256
  seed (amountX amountY deadline : U256) : Call Unit
  joinPool (shares maxX maxY deadline : U256) : Call Unit
  exitPool (shares minX minY deadline : U256) : Call Unit
  swapXForY (amountIn minOut deadline : U256) (certificate : Certificate) : Call U256
  swapYForX (amountIn minOut deadline : U256) (certificate : Certificate) : Call U256
  deriving Interface

inductive Event where
  | Added (provider : Indexed Address) (shares amountX amountY : U256)
  | Removed (provider : Indexed Address) (shares amountX amountY : U256)
  | Swap (trader tokenIn : Indexed Address) (amountIn amountOut : U256)
  deriving Events

def init : Constructor [Pair] Pair := fun p => do
  let x ← p.tokenX
  let y ← p.tokenY
  require (Expr.un .addressToUint x) < (Expr.un .addressToUint y) else Error.revert .InvalidPair
  require x != 0 else Error.revert .InvalidPair
  let curve ← p.curve
  Curve.validate curve
  require (← hasCode x) else Error.revert .InvalidPair
  require (← hasCode y) else Error.revert .InvalidPair
  return p

def Side.reserve : Side → Root (.value .u256)
  | .x => { name := "Omegyu.Std.AMM.reserveX" }
  | .y => { name := "Omegyu.Std.AMM.reserveY" }

def shares : StoreOf ERC20.State := Store.root _

def initialShares : U256 := 1000000000000000000

def provide : Action.Given Pair [U256, U256, U256] Unit := fun liquidity x y => do
  require 0 < x else Error.revert .Dust
  require 0 < y else Error.revert .Dust
  let nextX ← (← Side.x.reserve.ref.load) + x
  let nextY ← (← Side.y.reserve.ref.load) + y
  checkSize .x nextX
  checkSize .y nextY
  Side.x.reserve.ref ≔ nextX
  Side.y.reserve.ref ≔ nextY
  ERC20.mint shares caller liquidity
  let p ← immutable
  Settlement.collect p.tokenX x
  Settlement.collect p.tokenY y
  Event.emit (.Added caller liquidity x y)

def seed : IPool.seed.Handler.Given Pair := fun x y deadline => do
  Deadline.before deadline
  let supply ← shares.totalSupply.load
  require supply == 0 else Error.revert .Initialized
  provide initialShares x y

def joinPool : IPool.joinPool.Handler.Given Pair := fun liquidity maxX maxY deadline => do
  Deadline.before deadline
  let supply ← shares.totalSupply.load
  require 0 < supply else Error.revert .Empty
  let x ← Math.mulDivUp liquidity (← Side.x.reserve.ref.load) supply
  let y ← Math.mulDivUp liquidity (← Side.y.reserve.ref.load) supply
  require x ≤ maxX else Error.revert .Slippage
  require y ≤ maxY else Error.revert .Slippage
  provide liquidity x y

def exitPool : IPool.exitPool.Handler.Given Pair := fun liquidity minX minY deadline => do
  Deadline.before deadline
  let supply ← shares.totalSupply.load
  require 0 < supply else Error.revert .Empty
  let totalX ← Side.x.reserve.ref.load
  let totalY ← Side.y.reserve.ref.load
  let x ← Math.mulDiv liquidity totalX supply
  let y ← Math.mulDiv liquidity totalY supply
  require minX ≤ x else Error.revert .Slippage
  require minY ≤ y else Error.revert .Slippage
  require 0 < x else Error.revert .Dust
  require 0 < y else Error.revert .Dust
  Side.x.reserve.ref ≔ totalX - x
  Side.y.reserve.ref ≔ totalY - y
  ERC20.burn shares caller liquidity
  let p ← immutable
  Settlement.pay .contract p.tokenX caller x
  Settlement.pay .contract p.tokenY caller y
  Event.emit (.Removed caller liquidity x y)

def swap (side : Side) : Action.Given Pair [U256, U256, U256, Certificate] U256 :=
    fun input minimum deadline certificate => do
  Deadline.before deadline
  let x ← side.reserve.ref.load
  let y ← side.other.reserve.ref.load
  require 0 < x else Error.revert .Empty
  let next ← x + input
  checkSize side next
  let output ← quote side input x y certificate
  require 0 < output else Error.revert .Dust
  require minimum ≤ output else Error.revert .Slippage
  side.reserve.ref ≔ next
  side.other.reserve.ref ≔ y - output
  let p ← immutable
  Settlement.collect (side.token p) input
  Settlement.pay .contract (side.other.token p) caller output
  Event.emit (.Swap caller (side.token p) input output)
  return output

def impl : IPool.Impl.Given Pair where
  pair := immutable
  reserveX := Side.x.reserve.ref.load
  reserveY := Side.y.reserve.ref.load
  seed := seed
  joinPool := joinPool
  exitPool := exitPool
  swapXForY := swap .x
  swapYForX := swap .y

def liquidity {ι : Operand} : Module ι :=
  ERC20.module shares { metadata := some ⟨"Pool Share", "LP", 18⟩ }

def contract : RestrictedContract :=
  (impl.module ++ liquidity).deployed "Pool" init
    |>.around Lock.all
    |>.restrict fun p => Settlement.surface [p.tokenX, p.tokenY]

def certified := certify_contract contract [
  .method IPool.reserveX.sig (.total 2_400),
  .method IPool.reserveY.sig (.total 2_500) ] (fuel := 4096)

end Omegyu.Std.AMM
