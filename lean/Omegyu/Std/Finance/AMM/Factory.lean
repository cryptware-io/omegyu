import Omegyu.Dsl.Arguments
import Omegyu.Std.Finance.AMM
import Omegyu.Dsl.Creation

/-! # A deterministic pool factory

Each instance embeds the linked creation image. The only caller input
is a pair and its pricing terms. Token scales travel with their tokens.
The salt is the hash of the canonical pair and all curve terms. The registry
holds one address for every pool created.
-/

namespace Omegyu.Std.AMM.Factory

open Dsl

structure IFactory where
  getPool (pair : Pair) : View Address
  createPool (pair : Pair) : Call Address
  deriving Interface

inductive Error where
  | AlreadyCreated
  deriving Errors

inductive Event where
  | PoolCreated (tokenX tokenY pool : Indexed Address) (amplification scaleX scaleY : U256)
  deriving Events

structure Registry where
  pools : U256 → Address
  deriving Storable

def registry : StoreOf Registry := Store.root _

def reverse (p : Pair) : Pair :=
  ⟨p.tokenY, p.tokenX, ⟨p.curve.amplification, p.curve.scaleY, p.curve.scaleX⟩⟩

def canonical (p : Pair) : Pair :=
  if p.tokenX < p.tokenY then p else reverse p

def order : Action [Pair] Pair := fun p =>
  if (Expr.un .addressToUint p.tokenX) < (Expr.un .addressToUint p.tokenY) then
    pure p
  else
    pure (Pair.Expr.mk p.tokenY p.tokenX
      (Curve.Expr.mk p.curve.amplification p.curve.scaleY p.curve.scaleX))

def saltOf : Formula [Pair] U256 := fun p =>
  (ABI.encode p).keccak.asWord

def getPool : IFactory.getPool.Handler := fun request => do
  let p ← order request
  let key ← saltOf p
  registry.pools[key].load

def createPool (poolCode : Blueprint AMM.contract) : IFactory.createPool.Handler :=
    fun request => do
  let p ← order request
  let key ← saltOf p
  require (← registry.pools[key].load) == 0 else Error.revert .AlreadyCreated
  let pool ← poolCode.create3 key p
  registry.pools[key] ≔ pool
  Event.emit (.PoolCreated p.tokenX p.tokenY pool
    p.curve.amplification p.curve.scaleX p.curve.scaleY)
  return pool

def impl (poolCode : Blueprint AMM.contract) : IFactory.Impl where
  getPool := getPool
  createPool := createPool poolCode

set_option maxRecDepth 4096 in
def factory (poolCode : Blueprint AMM.contract) : Contract :=
  ((impl poolCode).module.around Lock.all).deployed "PoolFactory"
    (layout := .use (Layout.For.namespaced [Lock.default.decl, (Root.of Registry).decl]).layout)

/-- Resolve the creation image from the same compiler invocation used
for a standalone pool. No arbitrary bytecode is accepted on chain. -/
def linked : Except String Contract :=
  AMM.contract.blueprint.map factory

def certified := certify_equations linked [
  .method IFactory.getPool.sig (.total 2_764) ]

end Omegyu.Std.AMM.Factory
