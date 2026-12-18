import Omegyu.Compile.Resources.Dependency

/-!
# Method certificates that can be used as dependencies

Use the caller's formula when given limits for its children. A method
without calls discharges its own child premise. An existing total estimate
also stands alone, even for a method that forwards a fixed amount of gas.
-/

namespace Omegyu.Compile

open Evm.Gas Evm.Gas.Replay
open Resources (Route)

variable {calls : Calls} {e : Endpoint calls} {sig : Sig}

namespace Endpoint

abbrev analysis (e : Endpoint calls) :=
  Stack.checked (Stack.image e.image.program.runtime) calls.replies

def Entry (e : Endpoint calls) (sig : Sig) (s : Site) : Prop :=
  e.analysis.holds { input := (Route.method sig).input }
    s.original s.depth s.journal s.root ∧ s.root.returndata.size = 0 ∧ active s.root = 0

theorem entry {b : Evm.Block} {w original : Evm.World} {d g : Nat} {j : Journal}
    {msg : Evm.Message} (loaded : msg.code = e.code)
    (selected : (Route.method sig).Selects msg.data)
    (mode : sig.view = false → msg.static = false) :
    e.Entry sig ⟨original, d, g, j, .enter b msg w⟩ :=
  ⟨⟨Stack.enter b w loaded (Route.holds_for mode selected),
    Stack.Access.blank_holds _ (.enter b msg w), Stack.Slice.empty _, Stack.Cells.empty,
    True.intro⟩, rfl, entry_empty b msg w⟩

end Endpoint

def Dependency.Assumes (via : Option (Dependency calls)) (s : Site) : Prop :=
  match via with
  | some dep => dep.Applies s
  | none => True

def Dependency.Declared (e : Endpoint calls) (sig : Sig) (via : Option (Dependency calls)) : Prop :=
  match via with
  | some dep => ∀ site ∈ Demand.inventory e sig, ∀ demand ∈ dep.demands, demand.accepts site
  | none => True

/-- A resource claim indexed by the exact deployment and method. The
remaining hypotheses concern only the children of this invocation. -/
structure MethodCost (e : Endpoint calls) (sig : Sig) (via : Option (Dependency calls) := none) where
  supported : e.Supports sig
  price : FrameCost
  declared : Dependency.Declared e sig via
  covers : ∀ {s : Site}, e.Entry sig s → Dependency.Assumes via s →
    ∀ {h : Height s.root} {out : Answer s.initial (active s.root)},
      run calls.oracle s.original (s.initial + 1) s.initial (Nat.lt_succ_self _)
        s.depth s.journal s.root h = .ok out →
      price.Covers s.depth out.ledger.events (Evm.Fork.failed out.result) ∧
        out.result.visible.outputSize ≤ 32 * price.bound.reply

namespace MethodCost

variable {q : Stack.Formula}

def FormulaFor (e : Endpoint calls) (sig : Sig) (q : Stack.Formula) : Prop :=
  Stack.formula (Stack.image e.image.program.runtime) calls.replies e.fuel
    { input := (Route.method sig).input } = some q

def compose (supported : e.Supports sig) (found : FormulaFor e sig q)
    (dep : Dependency calls) (ok : Dependency.Declared e sig dep) : MethodCost e sig dep where
  supported := supported
  price := q.eval dep.cost
  declared := ok
  covers entry assumptions _ _ done :=
    Stack.formula_sound found entry.1 entry.2.1 entry.2.2 (Dependency.Applies.limits (dep := dep) assumptions) done

theorem leaf {s : Site} (found : FormulaFor e sig q) (zero : q.calls = 0)
    (entry : e.Entry sig s) : (Dependency.empty (calls := calls)).Applies s := by
  intro g r out budget edge
  cases edge with
  | called here hit _ _ _ _ _ =>
    exact False.elim (Stack.noCall entry.1 (zero ▸ Stack.Formula.count found) here _ hit.step)

def independent (supported : e.Supports sig) (found : FormulaFor e sig q)
    (zero : q.calls = 0) : MethodCost e sig where
  supported := supported
  price := q.eval ⟨⟨0, 0, 0⟩, 0⟩
  declared := True.intro
  covers entry _ _ _ done :=
    Stack.formula_sound found entry.1 entry.2.1 entry.2.2 (leaf found zero entry).limits done

/-- Reuse the inspector's total, including its limit on all child
spending. The descendants' stack and memory can be opaque. -/
def capped {a : Estimate} {k : Nat} (supported : e.Supports sig)
    (found : e.analysis.solve e.fuel { input := (Route.method sig).input } = some a)
    (cap : a.calls = some k) : MethodCost e sig where
  supported := supported
  price := ⟨a, ⟨k, 1024, Memory.capacity (a.localGas + k)⟩⟩
  declared := True.intro
  covers := by
    intro s entry _ h out done
    have cov := e.analysis.safe entry.1 found done
    conv at cov => arg 2; rw [entry.2.2]
    have used := cov.calls k cap
    have spend : out.ledger.events.gross ≤ a.localGas + k := by
      have bill := (cov.holds a.fits_budget).1
      simpa [Estimate.budget, Estimate.totalGas, cap, GasLimit.eval] using bill
    have peaks := Bounds.of_spend out.ledger spend entry.2.2
    refine ⟨⟨cov, used, fun e mem => peaks.2 e (List.mem_filter.mp mem).1⟩, ?_⟩
    apply Evm.Fork.run_output h done
    intro sample mem
    have high := (cov.peak sample mem).2
    rw [Nat.zero_max] at high
    exact high

variable {via : Option (Dependency calls)} {g : Nat} {r : Evm.Gas.Request g} {out : Answer g 0} {addr : Address}

/-- Check the actual code address, including when the storage owner
differs. A matching four-byte selector alone gives no price guarantee. -/
structure BackedBy (m : MethodCost e sig via) (addr : Address) (r : Evm.Gas.Request g) : Prop where
  target : r.msg.codeAddress = some addr
  ordinary : addr ∉ Evm.Fork.prague.system.precompiles
  localOnly : calls.oracle r = none
  loaded : r.msg.code = e.code
  selected : (Route.method sig).Selects r.msg.data
  mode : sig.view = false → r.msg.static = false
  enough : m.price.bound.total.gas ≤ g
  nested : Dependency.Assumes via (.enter r)

theorem BackedBy.sound {m : MethodCost e sig via} (bound : m.BackedBy addr r)
    (child : Evm.Fork.Child calls.oracle r out) :
    m.price.bound.Holds out.ledger.events out.result.visible ∧
      Evm.Fork.failed out.result = false := by
  have nonempty := bound.loaded.symm ▸ e.code_nonempty
  simp only [Evm.Fork.Child, bound.localOnly] at child
  have source := Evm.Fork.source child
  simp only [Evm.Fork.Source, Evm.Gas.Request.native, bound.target, bound.ordinary,
    decide_false, Bool.false_eq_true, ↓reduceIte, Option.isNone_some, nonempty] at source
  obtain ⟨body, rfl, actual, ran, events, eq⟩ := source
  obtain ⟨covered, reply⟩ := m.covers
    (Endpoint.entry bound.loaded bound.selected bound.mode) bound.nested ran
  have same := congrArg (fun x : (n : Nat) × Exit n => x.2.visible) eq
  constructor
  · rw [← events, ← show actual.result.visible = out.result.visible from same]
    exact ⟨covered.total, reply⟩
  have live := congrArg (fun x : (n : Nat) × Exit n => Evm.Fork.failed x.2) eq
  have charged : m.price.Covers r.depth out.ledger.events (Evm.Fork.failed out.result) := by
    rw [← events, ← show Evm.Fork.failed actual.result = Evm.Fork.failed out.result from live]
    exact covered
  exact charged.funded bound.enough

def atAddress (m : MethodCost e sig via) (addr : Address) : Dependency calls where
  demands := [⟨addr, sig, m.price.bound.total.gas⟩]
  cost := m.price.bound
  accepts r _ := m.BackedBy addr r
  sound child binding := (binding.sound child).1

end MethodCost

/-- With a dependency, substitute its bill and reply limit. Otherwise
use a leaf proof or an unconditional total, including fixed grants. -/
def Endpoint.methodCost (e : Endpoint calls) (sig : Sig)
    (via : Option (Dependency calls) := none) : Except String (MethodCost e sig via) := do
  if supported : e.Supports sig then
    match found : Stack.formula (Stack.image e.image.program.runtime) calls.replies e.fuel
        { input := (Route.method sig).input } with
    | none => throw s!"Cannot bound the call paths for {sig.name}"
    | some q =>
      match chosen : via with
      | some dep =>
        let ok ← Demand.check (Demand.inventory e sig) dep.demands
        return chosen.symm ▸ MethodCost.compose supported found dep ok.down
      | none =>
        if zero : q.calls = 0 then
          return chosen.symm ▸ MethodCost.independent supported found zero
        match solved : e.analysis.solve e.fuel { input := (Route.method sig).input } with
        | some a =>
          if let .plusCalls _ := (callBudget a).gas then
            throw s!"Supply the dependencies of {sig.name}"
          match cap : a.calls with
          | some _ => return chosen.symm ▸ MethodCost.capped supported solved cap
          | none => throw s!"Supply the dependencies of {sig.name}"
        | none => throw s!"Cannot bound the gas for {sig.name}"
  else
    throw s!"The endpoint does not implement {sig.name} with this signature"

end Omegyu.Compile
