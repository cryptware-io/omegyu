import Omegyu.Std.Finance.AMM.Factory.WorldLaw
import Omegyu.Check.Create3
import Tests.Pool

/-! # Creating, looking up and using a canonical pool -/

namespace Tests.PoolFactory

open Omegyu Omegyu.Check Omegyu.Std Omegyu.Std.AMM Omegyu.Std.AMM.Factory
open Tests.Pool

def manager : Address := 0x1234

def scenario : Test :=
  { name := "linked pool factory, reverse identity, collision and token settlement"
    check := do
      let mut net := Net.new { timestamp := 100 }
      for a in [x, y] do
        net ← net.deploy Token.contract lp a (10000000, ())
      let p : Pair := ⟨x, y, ⟨100, 10, 1⟩⟩
      let image ← AMM.contract.blueprint
      net ← net.prepareCreate3
      net ← net.deploy (factory image) lp manager ()
      let invalid : Pair := ⟨x, y, ⟨0, 10, 1⟩⟩
      let (n, _) ← net.prepare AMM.contract (toVal invalid, ())
      let (n, failed) ← n.call trader manager IFactory.createPool.sig (toVal invalid, ())
      expect "constructor refused" failed
        (.reverted (Failure.error Create3.Error.DeploymentFailed.decl []).data)
      let n ← after n lp manager IFactory.getPool.sig (toVal invalid, ()) [0]
      let (n, _) ← n.prepare AMM.contract (toVal p, ())
      let target := Create3.predict manager (key p)
      expect "prediction" (predict manager (reverse p)) target
      let n ← after n trader manager IFactory.getPool.sig (toVal p, ()) [0]
      let n ← after n trader manager IFactory.createPool.sig (toVal (reverse p), ()) [target.toWord]
      let n ← after n lp manager IFactory.getPool.sig (toVal p, ()) [target.toWord]
      let n ← after n lp manager IFactory.getPool.sig (toVal (reverse p), ()) [target.toWord]
      let (n, result) ← n.call lp manager IFactory.createPool.sig (toVal p, ())
      expect "duplicate" result
        (.reverted (Failure.error Factory.Error.AlreadyCreated.decl []).data)
      let n ← after n lp target IPool.pair.sig () [x.toWord, y.toWord, 100, 10, 1]
      let n ← after n lp x IERC20.approve.sig (target, 100000, ()) [1]
      let n ← after n lp y IERC20.approve.sig (target, 1000000, ()) [1]
      let n ← after n lp target IPool.seed.sig (100000, 1000000, 100, ())
      let n ← after n lp target IPool.reserveX.sig () [100000]
      discard <| after n lp target IPool.reserveY.sig () [1000000] }

end Tests.PoolFactory
