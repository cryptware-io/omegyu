import Omegyu.Compile.Resources.Certify
import Omegyu.Compile.Resources.Symbolic

/-!
# Calling a compiled contract

An endpoint identifies a deployment by its compiled runtime and typed
immutable values. A proposed price needs evidence for the selected
route, allocation safety and the inspector bound. Both uniform and
conditional certificates supply that evidence.
-/

namespace Omegyu.Compile

open Evm.Gas Evm.Gas.Replay Resources

structure Endpoint (calls : Calls) where
  contract : Contract
  share : Bool
  image : Compilation contract share
  immutables : contract.ctorResult.denote
  fuel : Nat
  quote : ByteArray → Option Rule
  valid : ∀ {data rule}, quote data = some rule → data.size < 2^256 →
    rule.route.Selects data ∧ Capacity.Adequate contract image.program rule.route ∧
      ∃ a, (inspector contract image.program calls.replies).infer fuel rule.route = some a ∧
        a.Fits rule.budget

variable {calls : Calls} {c : Contract} {share : Bool} {fuel : Nat}

def Checked.endpoint {plan : c.ResourcePlan} (checked : Checked plan calls.replies fuel share)
    (value : c.ctorResult.denote) : Endpoint calls where
  contract := c
  share := share
  image := ⟨checked.program, checked.compiled⟩
  immutables := value
  fuel := fuel
  quote data := some (plan.ruleFor data).val
  valid := by
    intro data rule chosen size
    cases chosen
    have mem := (plan.ruleFor data).property.1
    exact ⟨plan.selected size, checked.capacity _ mem, checked.report.estimate _ mem⟩

def Certified.endpoint {caps : List Cap} (release : Certified c caps calls fuel share)
    (value : c.ctorResult.denote) : Endpoint calls :=
  release.build.endpoint (calls := calls) value

def Symbolic.endpoint {sig : Sig} {bounds : Resources.Bounds} {scale : bounds.Scaling}
    {param : Parameter} (method : Symbolic c sig bounds scale param calls fuel share)
    (value : c.ctorResult.denote) : Endpoint calls where
  contract := c
  share := share
  image := ⟨method.program, method.compiled⟩
  immutables := value
  fuel := fuel
  quote data := do
    let _ ← method.quote data
    if method.capacity data then some (method.rule data) else none
  valid := by
    intro data rule chosen _
    obtain ⟨_, answer, rest⟩ := Option.bind_eq_some_iff.mp chosen
    split at rest
    · rename_i fits
      cases rest
      obtain ⟨selected, estimate⟩ := method.inspect (method.quote_iff.mp answer).1
      exact ⟨selected, method.adequate fits, estimate⟩
    · contradiction

namespace Endpoint

variable (e : Endpoint calls) {g : Nat} {r : Evm.Gas.Request g} {out : Answer g 0}

def words : List U256 := e.contract.ctorResult.encode e.immutables

def code : ByteArray := e.image.program.runtime ++ wordBytes e.words

theorem code_nonempty : e.code.size ≠ 0 := by
  rw [Endpoint.code, ByteArray.size_append]
  have := e.image.program.nonempty
  omega

/-- The storage owner and code address may differ under DELEGATECALL.
Match the code address and verify the entire loaded suffix in either case. -/
structure Link (addr : Address) (r : Evm.Gas.Request g) (out : Answer g 0) where
  rule : Rule
  target : r.msg.codeAddress = some addr
  ordinary : addr ∉ Evm.Fork.prague.system.precompiles
  localOnly : calls.oracle r = none
  loaded : r.msg.code = e.code
  small : r.msg.data.size < 2^64
  price : e.quote r.msg.data = some rule
  mode : rule.route.input.allowStatic = false → r.msg.static = false
  grant : Funded r out rule.budget.gas

/-- Check dynamic premises against the actual request and settlement.
A smaller grant cannot silently turn into an assumption about the callee. -/
def link (addr : Address) (r : Evm.Gas.Request g) (out : Answer g 0) :
    Option (e.Link addr r out) := do
  if h : r.msg.codeAddress = some addr ∧ addr ∉ Evm.Fork.prague.system.precompiles ∧
      r.msg.code = e.code ∧ r.msg.data.size < 2^64 then
    match localOnly : calls.oracle r with
    | some _ => none
    | none =>
      match price : e.quote r.msg.data with
      | none => none
      | some rule =>
        if ok : (rule.route.input.allowStatic = false → r.msg.static = false) ∧
            rule.budget.gas.eval (out.ledger.events.children r.depth).gross ≤ g then
          some ⟨rule, h.1, h.2.1, localOnly, h.2.2.1, h.2.2.2, price, ok.1, ok.2⟩
        else none
  else none

variable {e} {addr : Address}

/-- Discharge the bytecode premise for the caller, including a reverting callee. -/
theorem Link.handles {budget : Option Nat} (hit : e.Link addr r out) {known : Registry} (nested : known r) :
    Handles calls.oracle known r out budget := by
  obtain ⟨selected, _, a, solved, fits⟩ := e.valid hit.price (by have := hit.small; omega)
  have full : r.msg.code.size ≠ 0 := hit.loaded.symm ▸ e.code_nonempty
  exact Handles.bytecode (replies := calls.replies) (steps := e.fuel)
    hit.target hit.ordinary hit.localOnly hit.loaded full
    (Route.holds_for hit.mode selected) solved fits hit.grant (fun _ => nested)

/-- The child's actual return or revert and resulting world agree with
its own DSL handler at the actual depth. The caller supplies the source
representation and storage assumptions for that invocation. -/
theorem Link.sound (hit : e.Link addr r out)
    {used : Slot.Footprint} {ctx : Context} {models : Sim.Models ctx.self} {st : State}
    (child : Evm.Fork.Child calls.oracle r out)
    (source : CallPremises e.contract used { ctx with immutables := e.words } models
      st r.block r.msg r.world r.depth)
    (nested : Descendants calls.oracle r) :
    Matches e.contract used models r.world
      (e.contract.call { ctx with immutables := e.words } r.msg.data st)
      (Replay.result r.world out.result) := by
  obtain ⟨selected, capacity, _⟩ := e.valid hit.price (by have := hit.small; omega)
  obtain ⟨n, stable⟩ := hit.handles (budget := none) (known := fun _ => True) trivial child (fun _ => nested)
  have full : r.msg.code.size ≠ 0 := hit.loaded.symm ▸ e.code_nonempty
  have atFuel := stable n (Nat.le_refl _)
  rw [ite_eq_right full, Evm.Result.settle] at atFuel
  split at atFuel
  · contradiction
  have same : Evm.Frame.run .unbounded n r.depth r.world (.enter r.block r.msg r.world) =
      Replay.result r.world out.result := by
    exact congrArg (fun x : Evm.Outcome × Evm.World => Evm.Result.mk x.1 x.2) (Except.ok.inj atFuel)
  have sound := frame_sound r.depth e.image.compiled source.separates hit.loaded
    ⟨e.immutables, rfl⟩ source.facts source.represents hit.small source.covered n .unbounded
  rw [same] at sound
  rcases sound with ex | ⟨_, _, d, here, over⟩ | ⟨_, refused, _⟩ | matched
  · rw [result_live] at ex; contradiction
  · exact False.elim (capacity hit.mode selected here over)
  · have never {l : Nat} (x : Exit l) (fault : Evm.Fault) :
        x.visible ≠ .failed fault := by cases x <;> simp [Exit.visible]
    exact False.elim (refused.elim (never out.result _) (never out.result _))
  · exact matched

end Endpoint
end Omegyu.Compile
