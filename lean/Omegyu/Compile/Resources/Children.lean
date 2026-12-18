import Omegyu.Compile.Resources.Prague
import Omegyu.Evm.Prague.Precompile.ComputeLaw
import Omegyu.Evm.Resource.Links

/-!
# Using a callee's own certificate

The proof uses the code and grant of the child request, including on
STATICCALL and DELEGATECALL. The transaction's initial world and the
child's initial journal need not equal those of a fresh transaction.
-/

namespace Omegyu

open Evm.Gas Evm.Gas.Replay

namespace Evm.Prague.Precompile

def reference (ops : Crypto.Curves) : Address → Option Native := table.reference (host ops)

end Evm.Prague.Precompile

namespace Compile

/-- Execute native calls using Lean and the supplied curve primitives. -/
def Calls.curves (ops : Crypto.Curves) : Calls :=
  .precompiles (Evm.Prague.Precompile.host ops)

end Compile

namespace Evm.Gas.Replay

/-- For a caller using only Prague precompiles, prove input conditions
at reachable sites. The fee is computed from the actual input. -/
theorem precompiles {w : World} {d g : Nat} {journal : Journal} {root : Frame}
    {host : Precompile.Host}
    (sites : ∀ {k j f sub o u j' left budget a},
      Visit (Prague.Precompile.table.oracle host) w d g journal root k j f budget →
      Call (Prague.Precompile.table.oracle host) w d k j f sub o u j' left →
      d < callDepth → Boundary f sub a →
      f.msg.tx.precompiles a = Prague.Precompile.table.reference host a ∧
        (f.world.executable a).size = 0 ∧
        ∃ q, Prague.Precompile.table.quote a sub.msg.data = some q ∧ q.Covered budget (grant w j k f)) :
    Children (Prague.Precompile.table.oracle host) w d g journal root := by
  apply direct
  intro k j f sub o u j' left budget here hit below a warm site _ out _
  obtain ⟨registered, empty, q, priced, covered⟩ := sites here hit below site
  apply Handles.native (host := host) (a := a) (q := q) site.target _ _ priced covered rfl
  · exact site.transaction.symm ▸ registered
  · exact site.loaded.symm ▸ empty

variable {oracle : Oracle} {known : Registry} {g : Nat} {r : Request g} {out : Answer g 0}

/-- A total limit only tests the actual grant. An additive limit also
needs the gross debit of the child's descendants. -/
def Funded (r : Request g) (out : Answer g 0) (limit : GasLimit) : Prop :=
  limit.eval (out.ledger.events.children r.depth).gross ≤ g

theorem Handles.bytecode {budget : Option Nat} {a : Address} {code data : ByteArray} {replies : Stack.Replies oracle}
    {input : Stack.Input} {steps : Nat} {cost : Estimate} {limit : Budget}
    (target : r.msg.codeAddress = some a) (inactive : a ∉ Fork.prague.system.precompiles)
    (localOnly : oracle r = none) (loaded : r.msg.code = code ++ data)
    (nonempty : r.msg.code.size ≠ 0) (args : input.Holds r.msg)
    (solved : (Stack.checked (Stack.image code) replies).solve steps { input } = some cost)
    (fits : cost.Fits limit) (enough : Funded r out limit.gas)
    (again : cost.invokes → known r) :
    Handles oracle known r out budget := by
  intro child linked
  simp only [Fork.Child, localOnly] at child
  have source := Fork.source child
  simp only [Fork.Source, Request.native, target, inactive, decide_false, Bool.false_eq_true,
    ↓reduceIte, Option.isNone_some, nonempty] at source
  obtain ⟨body, rfl, actual, ran, events, eq⟩ := source
  let model := Stack.checked (Stack.image code) replies
  let root := Frame.enter r.block r.msg r.world
  have initial : model.holds { input } r.original r.depth r.journal root :=
    ⟨Stack.enter _ _ loaded args, Stack.Access.blank_holds _ root, Stack.Slice.empty _, Stack.Cells.empty, True.intro⟩
  have empty := entry_empty r.block r.msg r.world
  have cov := model.safe initial solved ran
  conv at cov => arg 2; rw [empty]
  have need := cov.required fits
  rw [events] at need
  have accepted := model.funded initial solved empty ran
    (by rw [events]; exact Nat.le_trans need enough)
  obtain ⟨n, run⟩ := restores model
    (fun h ok => Stack.checked_local (image := Stack.image code) (replies := replies) h ok)
    initial solved (fun calls => linked (again calls)) (.refl _) .start ran accepted
  have same : Frame.run .unbounded n r.depth r.world root = result r.world out.result :=
    run.trans (congrArg (fun x : (n : Nat) × Exit n => result r.world x.2) eq)
  have finished := result_live r.world out.result
  refine ⟨n, fun fuel le => ?_⟩
  change (if _ then _ else (Frame.run _ _ _ _ root).settle) = _
  rw [ite_eq_right nonempty, Frame.run_mono le (by
    rw [same]
    intro exhausted
    rw [exhausted] at finished
    contradiction), same, Result.settle, finished, ite_eq_right (by decide)]
  rfl

end Evm.Gas.Replay

namespace Compile.Checked

variable {c : Contract} {plan : c.ResourcePlan} {oracle : Evm.Gas.Oracle}
  {replies : Stack.Replies oracle} {fuel : Nat} {share : Bool}
  {known : Registry} {g : Nat} {r : Evm.Gas.Request g} {out : Answer g 0}

/-- Select the actual route, recover its checked execution bound, and
use it as a child proof. Only paths with a further call need registration. -/
theorem handles {budget : Option Nat} (build : Checked plan replies fuel share) {a : Address} {data : ByteArray}
    (target : r.msg.codeAddress = some a) (inactive : a ∉ Evm.Fork.prague.system.precompiles)
    (localOnly : oracle r = none) (loaded : r.msg.code = build.program.runtime ++ data)
    (size : r.msg.data.size < 2^256)
    (mode : (plan.ruleFor r.msg.data).val.route.input.allowStatic = false → r.msg.static = false)
    (enough : Funded r out (plan.ruleFor r.msg.data).val.budget.gas)
    (again : ∀ cost, (inspector c build.program replies).infer fuel
      (plan.ruleFor r.msg.data).val.route = some cost → cost.invokes → known r) :
    Handles oracle known r out budget := by
  obtain ⟨cost, solved, fits⟩ := build.report.estimate _ (plan.ruleFor r.msg.data).property.1
  have nonempty : r.msg.code.size ≠ 0 := by
    rw [loaded, ByteArray.size_append]
    have := build.program.nonempty
    omega
  exact Handles.bytecode (replies := replies) (steps := fuel) target inactive localOnly loaded
    nonempty (Resources.Route.holds_for mode (plan.selected size)) solved fits enough
    (again cost solved)

end Compile.Checked

end Omegyu
