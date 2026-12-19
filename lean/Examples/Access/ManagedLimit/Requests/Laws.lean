import Examples.Access.ManagedLimit.Laws
import Omegyu.Logic.Handler
import Examples.Access.ManagedLimit.Requests

/-! # Request logs and authority over the installed cap

With a passing control, swapping the two write assignments broke
`routes`, `request` and `changed`. Logging the executing account as
requester instead of the caller broke `request`. The external authority
owns the permission decisions, scheduling and consumption.
-/

namespace Examples.ManagedLimit.Requests

open Omegyu Omegyu.Std Omegyu.Std.AccessManaged

theorem routes :
    contract.entries = ManagedLimit.contract.entries ++
      [IRequests.requestLimit.sig.implement impl.requestLimit] ∧
    contract.receive = none ∧ contract.claims = [authorityClaim, flagClaim] ∧
    contract.calls = ManagedLimit.contract.calls ∧ contract.pays = false := by
  exact ⟨rfl, rfl, rfl, by decide +kernel, rfl⟩

/-- A request logs the caller and proposed limit without writing to storage. -/
theorem request (c : Context) (s : State) (x : U256) :
    ∃ post, (contract.handler IRequests.requestLimit.sig).run x c s = .ok ((), post) ∧
      post.logs = ⟨Event.LimitRequested.decl, (c.caller, x, ())⟩ :: s.logs ∧
      ∀ {τ} (p : Place (.value τ)), post.get p = s.get p := by
  exact ⟨_, rfl, rfl, fun _ => rfl⟩

/-- A successful update still requires the manager's authorization. -/
theorem changed (c : Context) (s post : State) (x : U256)
    (success : (contract.handler ILimit.setLimit.sig).run x c s = .ok ((), post)) :
    post.get cap.place = x ∧
    ∃ before, Authorized c s
        (ILimit.setLimit.sig.implement (ι := .unit) ManagedLimit.impl.setLimit) before ∧
      current post = current before ∧ active post = active before :=
  ManagedLimit.changed c s post x success

end Examples.ManagedLimit.Requests
