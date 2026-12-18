import Omegyu.Std.Finance.Lending
import Omegyu.Std.ERC.Token
import Omegyu.Check
import Tests.Interest

/-! # Two suppliers, a borrower, an operator and a third-party liquidator -/

namespace Tests.Lending

open Omegyu Omegyu.Dsl Omegyu.Check Omegyu.Std Omegyu.Std.Lending

structure IFeed where
  price : View U256
  setPrice (value : U256) : Call Unit
  deriving Interface

def cell : Root (.value .u256) := { name := "Lending.TestPrice" }

def feed : IFeed.Impl where
  price := cell.ref.load
  setPrice value := do cell.ref ≔ value

def oracle := feed.module.deployed "TestPrice"

def alice : Address := 0xa11ce
def bob : Address := 0xb0b
def carol : Address := 0xca201
def keeper : Address := 0xabc
def host : Address := 0x1234

def p : Parameters := ⟨0x121, 0x122, 0x123, 800000000000000000, Tests.Interest.curve⟩

def step (net : Net) (sender target : Address) (sig : Sig) (args : Values sig.params)
    (words : List U256 := []) : Except String Net := do
  let (after, result) ← net.call sender target sig args
  expect sig.name result (.returned (wordBytes words))
  return after

def denied (net : Net) (sender : Address) (sig : Sig) (args : Values sig.params)
    (reason : ErrorDecl) : Except String Unit := do
  let (_, result) ← net.call sender host sig args
  expect sig.name result (.reverted (Failure.error reason []).data)

def start : Except String Net := do
  let mut n := Net.new { timestamp := 100 }
  n ← n.deploy Token.contract alice p.loanToken (10000000000, ())
  n ← n.deploy Token.contract bob p.collateralToken (2000000000, ())
  n ← n.deploy oracle alice p.oracle ()
  n ← step n alice p.oracle IFeed.setPrice.sig (Risk.scale, ())
  n ← n.deploy Lending.contract alice host (toVal p, ())
  n ← step n alice p.loanToken IERC20.transfer.sig (carol, 400000000, ()) [1]
  n ← step n alice p.loanToken IERC20.transfer.sig (keeper, 2000000000, ()) [1]
  for who in [alice, bob, carol, keeper] do
    n ← step n who p.loanToken IERC20.approve.sig (host, BitVec.allOnes 256, ()) [1]
  n ← step n bob p.collateralToken IERC20.approve.sig (host, BitVec.allOnes 256, ()) [1]
  n ← step n alice host IMarket.supply.sig (600000000, 0, 600000000000000, alice, ())
    [600000000, 600000000000000]
  n ← step n carol host IMarket.supply.sig (0, 400000000000000, 400000000, carol, ())
    [400000000, 400000000000000]
  step n bob host IMarket.supplyCollateral.sig (1000000000, bob, ())

def scenario : Test := {
  name := "pooled market, delegation, LLTV, utilization, interest, repayment and loss"
  check := do
    let n ← start
    let draw := IMarket.borrow.sig
    denied n keeper draw (750000000, 0, 750000000000000, bob, keeper, ()) Error.Unauthorized.decl
    denied n bob draw (750000000, 0, 1, bob, bob, ()) Error.Slippage.decl
    let n ← step n bob host IMarket.setAuthorization.sig (keeper, true, ())
    let n ← step n keeper host draw (750000000, 0, 750000000000000, bob, bob, ())
      [750000000, 750000000000000]
    let n ← step n bob host IMarket.setAuthorization.sig (keeper, false, ())
    denied n keeper draw (50000000, 0, 50000000000000, bob, keeper, ()) Error.Unauthorized.decl
    let n ← step n bob host draw (0, 50000000000000, 50000000, bob, bob, ())
      [50000000, 50000000000000]
    let n ← step n alice host IMarket.borrowRate.sig () [1700000000]
    denied n bob draw (1, 0, 1000000, bob, bob, ()) Risk.Error.InsufficientCollateral.decl
    denied n alice IMarket.withdraw.sig (300000000, 0, 300000000000000, alice, alice, ())
      Std.Interest.Kink.Error.InsufficientLiquidity.decl
    denied n bob IMarket.withdrawCollateral.sig (1, bob, bob, ()) Risk.Error.InsufficientCollateral.decl
    denied n keeper IMarket.liquidate.sig (bob, 1000, 0, 1, 1000, ()) Risk.Error.Healthy.decl
    let n ← step n alice host IMarket.market.sig ()
      [1000000000, 1000000000000000, 800000000, 800000000000000, 100]
    let paid ← step n bob host IMarket.repay.sig (0, 800000000000000, 800000000, bob, ())
      [800000000, 800000000000000]
    let free ← step paid bob host IMarket.withdrawCollateral.sig (1000000000, bob, bob, ())
    discard <| step free alice host IMarket.withdraw.sig (0, 600000000000000, 600000000, alice, alice, ())
      [600000000, 600000000000000]
    let n := { n with chain := { n.chain with timestamp := 31536100 } }
    let n ← step n carol host IMarket.accrueInterest.sig ()
    let n ← step n carol host IMarket.market.sig ()
      [1044059169, 1000000000000000, 844059169, 800000000000000, 31536100]
    let n ← step n alice p.oracle IFeed.setPrice.sig (Risk.scale / 2, ())
    denied n keeper IMarket.liquidate.sig (bob, 1000000000, 0, 1, 470000001, ()) Error.Slippage.decl
    let n ← step n keeper host IMarket.liquidate.sig (bob, 1000000000, 0, 1000000000, 470000002, ())
      [470000002, 445466401656968]
    let n ← step n bob host IMarket.position.sig (bob, ()) [0, 0, 0]
    let n ← step n keeper p.collateralToken IERC20.balanceOf.sig (keeper, ()) [1000000000]
    let n ← step n keeper p.loanToken IERC20.balanceOf.sig (host, ()) [670000002]
    discard <| step n alice host IMarket.market.sig ()
      [670000002, 1000000000000000, 0, 0, 31536100] }

end Tests.Lending
