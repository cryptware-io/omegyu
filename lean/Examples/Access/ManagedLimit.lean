import Omegyu.Dsl.Budgets
import Omegyu.Std.Security.AccessManaged

/-! # A public limit administered by an OpenZeppelin AccessManager -/

namespace Examples.ManagedLimit

open Omegyu Omegyu.Dsl Omegyu.Std

structure ILimit where
  limit : View U256
  setLimit (value : U256) : Call Unit
  deriving Interface

def cap : Root (.value .u256) := { name := "ManagedLimit.cap" }

def impl : ILimit.Impl where
  limit := cap.ref.load
  setLimit value := do cap.ref ≔ value

def plan : Initializable.Plan [Address] where
  parts := [AccessManaged.managed impl.module {
    restricted := [ILimit.setLimit.sig] }]

def contract : Contract :=
  plan.api.deployed "ManagedLimit" plan.constructor

def proxy : Contract :=
  plan.module.deployed "ManagedLimitImpl" (layout := .proxy)

-- A scheduled update forwards the full calldata. Add the manager's gas
-- separately and include its revert data in the memory limit.
def limits {c : Contract} : List (Resources.Frozen c) := [
  .method ILimit.limit.sig (.total 2_300),
  .method ILimit.setLimit.sig (.memory { fixed := 35_646, rate := 9, stack := 17 }) ]

def certified := certify_equations contract limits

def certifiedProxy := certify_equations proxy limits

end Examples.ManagedLimit
