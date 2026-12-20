import Omegyu.Dsl.Budgets
import Omegyu.Std.ERC.UUPS.Custom

/-! # UUPS with a preapproved implementation and an executor

Deployment fixes both addresses. The executor controls when the change
happens and supplies the migration payload. Review both the code and the
candidate's handling of that payload before approving a release.
-/

namespace Examples.Release

open Omegyu Omegyu.Dsl Omegyu.Std

structure IRelease where
  executor : View Address
  candidate : View Address
  deriving Interface

structure Approval where
  executor : Address
  candidate : Address
  deriving Storage

inductive Error where
  | InvalidApproval
  | UnauthorizedUpgrade
  deriving Errors

def impl : IRelease.Impl where
  executor := Approval.store.executor.load
  candidate := Approval.store.candidate.load

def approve : Constructor [Address, Address] Unit := fun executor target => do
  require executor != 0 && target != 0 else Error.revert .InvalidApproval
  Approval.store.executor ≔ executor
  Approval.store.candidate ≔ target

/-- The approval with the constructor that records it, once. -/
def approval : Part [Address, Address] Unit :=
  impl.module.behind approve |>.once Approval.store.executor

def authorizeUpgrade : Action [Address] Unit := fun target => do
  let executor ← Approval.store.executor.load
  let candidate ← Approval.store.candidate.load
  require caller != 0 && caller == executor && target == candidate else
    Error.revert .UnauthorizedUpgrade

def contract : Contract :=
  UUPS.custom "Release" authorizeUpgrade approval

def certified := certify_equations contract [
  .method IRelease.executor.sig (.total 2_300),
  .method IRelease.candidate.sig (.total 2_300),
  .method IUUPS.upgradeToAndCall.sig (.memory { fixed := 42_827, rate := 6, stack := 15 }) ]

end Examples.Release
