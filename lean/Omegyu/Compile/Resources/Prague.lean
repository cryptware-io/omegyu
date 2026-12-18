import Omegyu.Compile.Resources.Analysis
import Omegyu.Compile.Resources.Capacity
import Omegyu.Evm.Resource.Stack.Replay
import Omegyu.Evm.Resource.Stack.Native

/-!
# Automatic bounds for compiled contracts

The inspector begins at the first byte of the dispatcher and constrains
the bytes identifying the route and any explicitly bounded words.
Other arguments can be malformed.
-/

namespace Omegyu

open Evm.Gas

namespace Resources.Route

/-- For a billed Prague transaction, calldata always fits in a word.
There is no extra length premise on the sender. -/
theorem billed_iff {oracle : Evm.Gas.Oracle .prague} {sig : Sig} {t : Envelope}
    {b : Evm.Block} {w : Evm.World} {r : Receipt t .prague}
    (billed : transact oracle t b w = .ok r) :
    (Route.method sig).Selects t.data ↔
      4 ≤ t.data.size ∧ U256.ofBytes (t.data.extract 0 4) = selector sig.name sig.params := by
  apply method_iff
  have := Evm.Fork.data_size billed
  omega

end Resources.Route

/-- A billed transaction supplies the length bound, including malformed
calldata and unknown selectors. -/
theorem Contract.ResourcePlan.billed {c : Contract} (plan : c.ResourcePlan)
    {oracle : Evm.Gas.Oracle .prague} {t : Envelope} {b : Evm.Block}
    {w : Evm.World} {r : Receipt t .prague} (done : transact oracle t b w = .ok r) :
    (plan.ruleFor t.data).val.route.Selects t.data :=
  plan.selected (by have := Evm.Fork.data_size done; omega)

namespace Compile

variable {oracle : Evm.Gas.Oracle .prague} {c : Contract}

/-- A single jump table and executable prefix serve the whole inventory. -/
def inspector (c : Contract) (program : Compiled) (replies : Stack.Replies oracle) :
    Inspector Stack.Tracked c program oracle where
  toAnalysis := Stack.checked (Stack.image program.runtime) replies
  start r := { input := r.input }
  entry _ _ b _ world _ _ _ code write selected :=
    ⟨Stack.enter b world code (Resources.Route.input_holds write selected),
      Stack.Access.blank_holds _ (Evm.Frame.enter b _ world), Stack.Slice.empty _, Stack.Cells.empty, True.intro⟩

/-- A build carries the exact compiler result, resource report and
capacity evidence for its runtime. Explicit and inferred proofs use
the same constructor. The proof fields erase at execution. -/
structure Checked (plan : c.ResourcePlan) (replies : Stack.Replies oracle) (fuel : Nat) (share : Bool) where
  program : Compiled
  compiled : compile c share = .ok program
  report : (inspector c program replies).Report fuel plan.rules
  capacity : Capacity.Inventory c program plan.rules

theorem Checked.verified {plan : c.ResourcePlan} {replies : Stack.Replies oracle}
    {fuel : Nat} {share : Bool} (build : Checked plan replies fuel share) :
    Verified plan build.program oracle :=
  Inspector.Report.verified _ build.report

/-- A chosen interpreter together with its justification for reply sizes. -/
structure Calls where
  oracle : Evm.Gas.Oracle .prague
  replies : Stack.Replies oracle

/-- Prague prices, with native results supplied by the transaction.
Inference does not read this registry or link a cryptographic backend. -/
def Calls.prague : Calls := ⟨_, .prague Precompile.Table.Bills.registered⟩

/-- Use a fixed provider at execution time, including partial witnesses. -/
def Calls.precompiles (host : Precompile.Host) : Calls :=
  ⟨_, .prague (Precompile.Table.Bills.fixed host)⟩

def Calls.interpreted : Calls := ⟨_, .interpreted⟩

def Calls.external {oracle : Evm.Gas.Oracle .prague} {limit : Nat → Nat}
    (bound : Evm.Fork.ReplyBound oracle limit) : Calls :=
  ⟨oracle, .ofBound bound⟩

variable {other : Evm.Gas.Oracle .prague} {left : Stack.Replies oracle}
  {right : Stack.Replies other} {p : Compiled} {fuel : Nat} {share : Bool}

theorem infer_eq (same : left.bound = right.bound) (route : Resources.Route) :
    (inspector c p left).infer fuel route = (inspector c p right).infer fuel route :=
  congrFun (Stack.checked_eq same (Stack.image p.runtime) fuel) { input := route.input }

/-- Reuse the inventory and every estimate with another certified
provider of the same tariff. Only the proof of validity changes. -/
def Inspector.Report.forReplies {rules : List Resources.Rule}
    (report : (inspector c p left).Report fuel rules)
    (right : Stack.Replies other) (same : left.bound = right.bound := by rfl) :
    (inspector c p right).Report fuel rules where
  items := report.items
  inventory := report.inventory
  valid x mem := by
    rw [← infer_eq same]
    exact report.valid x mem

def Checked.forReplies {plan : c.ResourcePlan} (build : Checked plan left fuel share)
    (right : Stack.Replies other) (same : left.bound = right.bound := by rfl) :
    Checked plan right fuel share :=
  ⟨build.program, build.compiled, build.report.forReplies right same, build.capacity⟩

/-- Bind a report to the emitted bytes and check the remaining source
allocation obligations. Inference and a fully specified plan meet here. -/
def Checked.finish {plan : c.ResourcePlan} {replies : Stack.Replies oracle}
    {fuel : Nat} {share : Bool} {p : Compiled} (emitted : compile c share = .ok p)
    (report : (inspector c p replies).Report fuel plan.rules) :
    Except String (Checked plan replies fuel share) :=
  if safe : Capacity.routes .prague c (plan.rules.map Resources.Rule.route) then
    .ok ⟨p, emitted, report, Capacity.inventory safe⟩
  else .error "Allocation bounds inconclusive. Supply capacity evidence or refine the inputs."

end Compile

/-- Check all declared bounds on the emitted runtime and discharge
allocation safety on the same inventory. An inconclusive analysis
still permits an independently proved `Compile.Checked` value. -/
def Contract.ResourcePlan.compile {c : Contract} (plan : c.ResourcePlan)
    (calls : Compile.Calls := .prague)
    (fuel : Nat := 1024) (share : Bool := true) :
    Except String (Compile.Checked plan calls.replies fuel share) :=
  match emitted : Compile.compile c share with
  | .error err => .error err
  | .ok p =>
    match (Compile.inspector c p calls.replies).verify plan fuel with
    | .error err => .error err.message
    | .ok report => Compile.Checked.finish emitted report

end Omegyu
