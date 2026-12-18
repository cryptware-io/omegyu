import Tests.Gas.WrappedImage
import Omegyu.Compile.Law.Sound.History

/-!
# Wrapped's bounds for all inputs and initial worlds

Reuse the bytes and proof produced by the budget declaration. A successful
`budgets.compile` checks the compiler equation for that image.
-/

namespace Examples.Wrapped.Resources
open Omegyu Evm Evm.Gas
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def image := budgets.evidence.program

/-- The constructor pays for nineteen memory words and deposits 589
bytes. This bound includes the whole deposit, before refunds. -/
theorem creation_limit :
    Compile.Deployment.estimate image .interpreted 160 =
      some { work := 88, stack := 3, memory := 19 } ∧
    Compile.Deployment.deposit contract image = 117800 ∧
    Compile.Capacity.Constructor contract image := by
  refine ⟨by decide +kernel, by decide +kernel, Compile.Capacity.constructor_sound ?_⟩
  decide +kernel

def model := Compile.inspector contract image .interpreted

/-- The literal certificate covers every host supplying Prague witnesses. -/
theorem verified (host : Precompile.Host) :
    Compile.Verified budgets.toResourcePlan image (Prague.Precompile.table.oracle host) :=
  budgets.evidence.verified (.precompiles host) rfl

private def withdrawal : Estimate :=
  { work := 60_701, stack := 11, memory := 3, calls := some 20_000, invokes := true }

private theorem inferred : model.infer 160 (.method IWrapped.withdraw.sig) = some withdrawal := by
  decide +kernel

/-- The caller can budget a fixed total without knowing who receives
the payment. A recipient can still refuse it or run out of gas. -/
theorem withdraw {t : Envelope} {b : Evm.Block} {w : Evm.World} {addr : Address}
    {words : List U256} {r : Receipt t .prague}
    (installed : Compile.Installed contract image addr words w)
    (sent : t.to = some addr) (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact simulate t b w = .ok r)
    (selected : (Omegyu.Resources.Route.method IWrapped.withdraw.sig).Selects t.data) :
    r.own.gas ≤ 60_710 ∧ r.otherGas ≤ 20_000 ∧
    r.own.memory ≤ 3 ∧ r.own.stack ≤ 11 ∧
    (80_710 ≤ t.budget .prague → Evm.Fork.failed r.answer.result = false) := by
  have cov := installed.ensures sent ordinary billed selected (model.covers inferred)
  have limits := cov.holds (limit := ⟨.plusCalls 60_710, 3, 11⟩)
    (by simp [Estimate.Fits, Estimate.localGas, withdrawal, Memory.price])
  have cost := Budget.plusCalls.mp limits
  refine ⟨(Bounds.le_iff.mp cost).1, cov.calls _ rfl, limits.2.1, limits.2.2, ?_⟩
  exact installed.funded sent ordinary billed selected inferred withdrawal.fits_budget

private def depositRule : Omegyu.Resources.Rule :=
  .method IWrapped.deposit.sig { gas := .total 24_100, memory := 2, stack := 6 }

private def depositEstimate : Estimate :=
  { work := 24_026, stack := 6, memory := 2 }

private theorem deposit_bound : model.infer 160 depositRule.route = some depositEstimate := by
  decide +kernel

private theorem deposit_capacity : Compile.Capacity.Adequate contract image depositRule.route :=
  Compile.Capacity.adequate (rs := [depositRule.route]) (by decide +kernel) List.mem_cons_self

/-- On a deposit the certificate discharges the child premise. The
only observable outcomes are those of Wrapped's DSL method. -/
theorem deposit {t : Envelope} {b : Evm.Block} {w : Evm.World} {addr : Address}
    {words : List U256} {r : Receipt t .prague} {ctx : Context}
    {R : Compile.Sim.Models ctx.self} {used : Slot.Footprint} {st : Omegyu.State}
    (installed : Compile.Installed contract image addr words w)
    (sent : t.to = some addr) (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact simulate t b w = .ok r)
    (selected : depositRule.route.Selects t.data)
    (enough : 24_100 ≤ t.budget .prague)
    (source : Compile.CallPremises contract used { ctx with immutables := words } R st b
      (image.message t addr words) r.entered) :
    Compile.Settled contract used R r (contract.call { ctx with immutables := words } t.data st) :=
  installed.metered sent ordinary billed selected deposit_bound
    (by simp [Estimate.Fits, Estimate.totalGas, Estimate.localGas, depositRule, depositEstimate,
      Omegyu.Resources.Rule.method, Memory.price]) enough (ctx := ctx) deposit_capacity source (by
        intro invokes
        contradiction)

#print axioms Compile.Checked.deploy_calls_sound
#print axioms Compile.Lifetime.at_call
#print axioms creation_limit
#print axioms deposit
#print axioms verified
#print axioms withdraw

end Examples.Wrapped.Resources
