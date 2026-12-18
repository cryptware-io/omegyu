import Omegyu.Compile.Law.Sound.Composition
import Omegyu.Compile.Resources.MethodCost

/-!
# From a linked method certificate to a transaction

Replay and source semantics still check the external effects. A tighter
funding proof can now replace the inspector's unconditional allowance
for arbitrary return buffers and arbitrary child costs.
-/

namespace Omegyu.Compile

open Evm.Gas Evm.Gas.Replay

variable {calls : Calls} {e : Endpoint calls} {sig : Sig} {via : Option (Dependency calls)}
  {a : Address} {w : Evm.World} {t : Envelope} {b : Evm.Block} {r : Receipt t}

namespace MethodCost

/-- This proof needs the loaded runtime and the dependency facts for
its calls. It does not require a source-state model or a funded parent. -/
theorem measure (m : MethodCost e sig via) (code : w.CodeAt a e.code)
    (sent : t.to = some a) (ordinary : a ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact calls.oracle t b w = .ok r)
    (selected : (Resources.Route.method sig).Selects t.data)
    (linked : Dependency.Assumes via (Network.entry e b w a r)) :
    m.price.Covers 0 r.events (Evm.Fork.failed r.answer.result) := by
  have installed : Installed e.contract e.image.program a e.words w :=
    ⟨⟨e.share, e.image.compiled⟩, ⟨e.immutables, rfl⟩, code⟩
  obtain ⟨_, actual, ran, events, eq⟩ := installed.frame sent ordinary billed
  have loaded : (t.message a e.code).code = e.code := by simp [Envelope.message, sent]
  have data : (t.message a e.code).data = t.data := by simp [Envelope.message, sent]
  have initial : e.Entry sig (Network.entry e b w a r) :=
    Endpoint.entry loaded (data.symm ▸ selected) (fun _ => rfl)
  have same := congrArg (fun x : (n : Nat) × Exit n => Evm.Fork.failed x.2) eq
  rw [← events, ← show Evm.Fork.failed actual.result = Evm.Fork.failed r.answer.result from same]
  exact (m.covers initial linked ran).1

/-- Both the local frame peaks and the peaks over the entire tree.
The receipt includes intrinsic gas and settlement of refunds. -/
theorem receipt {p : FrameCost} (covered : p.Covers 0 r.events (Evm.Fork.failed r.answer.result)) :
    p.budget.Holds 0 r.events ∧ p.bound.total.Covers r.events ∧
      r.gasUsed ≤ max (Evm.Fork.prague.fees.floor t) (t.intrinsic .prague + p.bound.total.gas) := by
  have bound := (r.budget covered.holds).1
  exact ⟨covered.holds, covered.total, bound⟩

end MethodCost

namespace Network

variable {net : Network calls} {used : Domain} {domain : Invocation.Continuation calls}
    {s : State} {oracle : Oracle} {rule : Resources.Rule}

/-- The same source assumptions as `Closed.call_sound`. The quoted
rule supplies allocation safety and replay. Only the linked cost has
to fit in the transaction gas. -/
theorem Closed.linked (closed : net.Closed used domain) (m : MethodCost e sig via)
    (known : net.lookup a = some e) (loaded : net.Loaded w)
    (sent : t.to = some a) (ordinary : a ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact calls.oracle t b w = .ok r)
    (selected : (Resources.Route.method sig).Selects t.data)
    (linked : Dependency.Assumes via (entry e b w a r))
    (enough : m.price.bound.total.gas ≤ t.budget .prague)
    (quote : e.quote t.data = some rule)
    (start : net.Realizes used a s r.entered)
    (input : domain (transaction e t b a oracle) s)
    (children : Children calls.oracle w 0 (t.budget .prague) (t.warm b w a) (entry e b w a r).root) :
    Settled e.contract (used.slots a) (net.models used a) r
        (e.contract.call (invocation t b a oracle e.words) t.data s) ∧
      m.price.budget.Holds 0 r.events ∧ m.price.bound.total.Covers r.events ∧
      r.gasUsed ≤ max (Evm.Fork.prague.fees.floor t) (t.intrinsic .prague + m.price.bound.total.gas) := by
  have code := (loaded a e known).1
  have installed : Installed e.contract e.image.program a e.words w :=
    ⟨⟨e.share, e.image.compiled⟩, ⟨e.immutables, rfl⟩,
      ⟨code, .inr (by rw [code]; exact e.code_nonempty)⟩⟩
  obtain ⟨route, capacity, _, found, _⟩ :=
    e.valid quote (by have := Evm.Fork.data_size billed; omega)
  have covered := m.measure installed.account sent ordinary billed selected linked
  refine ⟨?_, MethodCost.receipt covered⟩
  exact installed.metered_of_live (rule := rule) (ctx := invocation t b a oracle)
    sent ordinary billed route found (covered.funded (out := r.answer) enough) capacity
    (closed.premises input start) (fun _ => children)

end Network
end Omegyu.Compile
