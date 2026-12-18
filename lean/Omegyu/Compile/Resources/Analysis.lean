import Omegyu.Compile.Resources
import Omegyu.Evm.Resource.Outcomes

/-!
# Checking all public budgets with one analysis

An image analysis must cover every constructor value and all calldata
for the selected route. A precise user proof and an automatic certificate
both supply `Verified`. Rejecting an estimate is inconclusive.
-/

namespace Omegyu.Compile

open Evm.Gas Resources

variable {backend : Target} {c : Contract} {program : Compiled backend}
  {oracle : Evm.Gas.Oracle backend.fork} {σ : Type}

/-- Initial abstract states are tied to the emitted bytes. The proof
includes arbitrary storage, caller, payment, block and access list. -/
structure Inspector (σ : Type) (c : Contract) (program : Compiled backend)
    (oracle : Evm.Gas.Oracle backend.fork) extends Analysis σ oracle where
  start : Route → σ
  entry : ∀ (route : Route) (v : c.ctorResult.denote) (b : Evm.Block) (msg : Evm.Message)
    (world original : Evm.World) (j : Journal) (d : Nat),
    msg.code = program.runtime ++ wordBytes (c.ctorResult.encode v) →
    msg.static = false → route.Selects msg.data →
    holds (start route) original d j
      (Evm.Frame.enter b msg world backend.fork.isa.decode)

namespace Inspector

variable (model : Inspector σ c program oracle)

def infer (fuel : Nat) (route : Route) : Option Estimate :=
  model.solve fuel (model.start route)

/-- A complete report distinguishes a local REVERT from both success
and exceptional termination. Use the aggregate for initial funding. -/
def byExit (route : Route) (fuel : Nat := 1024) : Option Outcomes :=
  model.outcomes fuel (model.start route)

/-- Explore all public routes even if one of them is inconclusive. -/
def profile (fuel : Nat := 1024) : List (Route × Option Estimate) :=
  (routes c).map fun route => (route, model.infer fuel route)

theorem inventory (fuel : Nat) : (model.profile fuel).map Prod.fst = routes c := by
  simp [profile, Function.comp_def]

theorem covers {fuel : Nat} {route : Route} {a : Estimate}
    (found : model.infer fuel route = some a) :
    Ensures c program route oracle (a.Covers 0) := by
  intro value b msg world original j g d code write input f out run
  have start := model.entry route value b msg world original j d code write input
  have cov := model.safe start found run
  conv at cov => arg 2; rw [entry_empty b msg world backend.fork.isa.decode]
  exact cov

theorem bounded {fuel : Nat} {r : Rule} {a : Estimate}
    (found : model.infer fuel r.route = some a) (fits : a.Fits r.budget) :
    Bounded c program r oracle := by
  intro value b msg world original j g d code write input f out run
  exact (model.covers found value b msg world original j g d code write input out run).holds fits

/-- Reverts can be intentional. With sufficient caller gas a metered
run can only return or revert, even when a child exhausts its grant. -/
theorem funded {fuel : Nat} {route : Route} {a : Estimate}
    (found : model.infer fuel route = some a)
    (value : c.ctorResult.denote) (b : Evm.Block) (msg : Evm.Message)
    (world original : Evm.World) (j : Journal) (g d : Nat)
    (code : msg.code = program.runtime ++ wordBytes (c.ctorResult.encode value))
    (write : msg.static = false) (input : route.Selects msg.data) :
    let f := Evm.Frame.enter b msg world backend.fork.isa.decode
    ∀ out : Answer g (active f),
      run oracle original (g + 1) g (Nat.lt_succ_self _) d j f (Nat.zero_le _) = .ok out →
      a.localGas + (out.ledger.events.children d).gross ≤ g →
      Evm.Fork.failed out.result = false := by
  intro f out run
  exact model.toAnalysis.funded
    (model.entry route value b msg world original j d code write input)
    found (entry_empty b msg world backend.fork.isa.decode) run

inductive Issue where
  /-- The model could not cover a path within the analysis depth. -/
  | unknown (route : Route)
  /-- The upper bound is too loose to certify this declaration. -/
  | inconclusive (rule : Rule) (upper : Estimate)
  deriving Repr

def routeName : Route → String
  | .method sig => signature sig.name sig.params
  | .receive => "receive()"
  | .short true => "empty or short calldata"
  | .short false => "short calldata"
  | .unknown _ => "unknown selector"
  | .within r _ => routeName r

def gasTarget : GasLimit → String
  | .total n => s!"{n} total"
  | .plusCalls n => s!"{n} plus calls"

/-- Diagnostics report upper bounds. An estimate above the target
does not establish that any execution actually exceeds the target. -/
def Issue.message : Issue → String
  | .unknown r => s!"{routeName r}: resource analysis inconclusive. Check the analysis depth and input bounds."
  | .inconclusive r a =>
    let b := r.budget
    let total := match a.totalGas with
      | some n => s!"{n} total, {a.localGas} local"
      | none => s!"{a.localGas} local, child gas unbounded"
    s!"{routeName r.route}: cannot certify resource limits\n" ++
      s!"  declared: gas {gasTarget b.gas}, memory {b.memory}, stack {b.stack}\n" ++
      s!"  inferred: gas {total}, memory {a.memory}, stack {a.stack}"

/-- Keep the numerical estimates together with the evidence for reuse
in proofs and in build tools. The report covers the exact input list. -/
structure Report (fuel : Nat) (rules : List Rule) where
  items : List (Rule × Estimate)
  inventory : items.map Prod.fst = rules
  valid : ∀ item ∈ items, model.infer fuel item.1.route = some item.2 ∧ item.2.Fits item.1.budget

theorem Report.estimate {rules : List Rule} {fuel : Nat} (report : model.Report fuel rules)
    {r : Rule} (mem : r ∈ rules) :
    ∃ a, model.infer fuel r.route = some a ∧ a.Fits r.budget := by
  rw [← report.inventory, List.mem_map] at mem
  obtain ⟨⟨r, a⟩, used, rfl⟩ := mem
  exact ⟨a, report.valid _ used⟩

theorem Report.verified {plan : c.ResourcePlan} {fuel : Nat}
    (report : model.Report fuel plan.rules) : Verified plan program oracle := by
  intro r mem
  obtain ⟨_, found, fits⟩ := report.estimate model mem
  exact model.bounded found fits

/-- Check one route. Both inferred budgets and complete declarations
use this constructor, so no second traversal of the bytecode is needed. -/
def accept (fuel : Nat) (route : Route) (budget : Estimate → Budget) (answer : Option Estimate)
    (checked : model.infer fuel route = answer) :
    Except Issue {a : Estimate // model.infer fuel route = some a ∧ a.Fits (budget a)} :=
  match answer with
  | none => .error (.unknown route)
  | some a =>
    if fits : a.permits (budget a) then .ok ⟨a, checked, Estimate.permits_iff.mp fits⟩
    else .error (.inconclusive ⟨route, budget a⟩ a)

def certify (fuel : Nat) (route : Route) (budget : Estimate → Budget) :
    Except Issue {a : Estimate // model.infer fuel route = some a ∧ a.Fits (budget a)} :=
  model.accept fuel route budget (model.infer fuel route) rfl

/-- Certify the inventory in one traversal. Each estimate is computed
once and only a passing result can be used as evidence. -/
def verifyRules (fuel : Nat) : (rules : List Rule) →
    Except Issue (model.Report fuel rules)
  | [] => .ok ⟨[], rfl, by simp⟩
  | r :: rs =>
    match model.certify fuel r.route (fun _ => r.budget) with
    | .error issue => .error issue
    | .ok a =>
      match verifyRules fuel rs with
      | .error issue => .error issue
      | .ok tail => .ok ⟨(r, a.val) :: tail.items, congrArg (r :: ·) tail.inventory, by
        intro item mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact a.property
        · exact tail.valid _ later⟩

def verify (plan : c.ResourcePlan) (fuel : Nat) : Except Issue (model.Report fuel plan.rules) :=
  model.verifyRules fuel plan.rules

/-- A kernel proof of successful verification recovers the report,
including the estimates needed to specialize to another provider. -/
def requireReport {plan : c.ResourcePlan} {fuel : Nat} (ok : (model.verify plan fuel).isOk = true) :
    model.Report fuel plan.rules := by
  cases h : model.verify plan fuel with
  | ok report => exact report
  | error => rw [h] at ok; contradiction

end Inspector

namespace Installed

variable {t : Envelope} {b : Evm.Block} {world : Evm.World} {addr : Address}
  {words : List U256} {receipt : Receipt t backend.fork} {model : Inspector σ c program oracle}
  {fuel : Nat} {route : Route} (installed : Installed c program addr words world)
  (sent : t.to = some addr) (ordinary : addr ∉ backend.fork.system.precompiles)
  (billed : transact oracle t b world = .ok receipt) (selected : route.Selects t.data)

include installed sent ordinary billed selected

/-- Select the estimate by the actual exit of the installed frame.
An absent case in a completed report excludes that outcome. -/
theorem byExit {report : Outcomes} (found : model.byExit route fuel = some report) :
    ∃ a, report receipt.answer.result.ending = some a ∧
      a.Covers 0 0 receipt.events (Evm.Fork.failed receipt.answer.result) := by
  obtain ⟨v, rfl⟩ := installed.typed
  obtain ⟨_, actual, run, trace, result⟩ := installed.frame sent ordinary billed
  have entry := model.entry route v b
    (t.message addr (program.runtime ++ wordBytes (c.ctorResult.encode v))) receipt.entered world
    (t.warm b world addr backend.fork) 0
    (by simp [Envelope.message, sent]) rfl (by simpa [Envelope.message, sent] using selected)
  obtain ⟨a, hit, covered⟩ := model.partition entry found run
  have kind := congrArg (fun x : (n : Nat) × Exit n => x.2.ending) result
  have failed := congrArg (fun x : (n : Nat) × Exit n => Evm.Fork.failed x.2) result
  refine ⟨a, kind ▸ hit, ?_⟩
  conv at covered => arg 2; rw [entry_empty _ _ _ backend.fork.isa.decode]
  dsimp only at failed
  rw [trace, failed] at covered
  exact covered

/-- Every profile entry bounds a billed execution. An unknown route only
gets the protocol limits implied by the actual grant. -/
theorem profile {estimate : Option Estimate}
    (listed : (route, estimate) ∈ model.profile fuel) :
    ((estimate.map Estimate.budget).getD (.protocol (t.budget backend.fork))).Holds
      0 receipt.events := by
  obtain ⟨key, _, same⟩ := List.mem_map.mp listed
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  cases h : model.infer fuel key with
  | none => exact Budget.universal receipt.answer.ledger (Nat.le_refl _) _
  | some a =>
    have cov := installed.ensures sent ordinary billed selected (model.covers h)
    exact cov.holds a.fits_budget

/-- Supplying a certified total excludes an exceptional halt in this
frame. A local declaration has the same consequence when the grant
also covers the actual child bill. Intentional reverts remain possible. -/
theorem funded {a : Estimate} {limit : Budget}
    (found : model.infer fuel route = some a) (fits : a.Fits limit)
    (enough : limit.gas.eval receipt.otherGas ≤ t.budget backend.fork) :
    Evm.Fork.failed receipt.answer.result = false := by
  have cov := installed.ensures sent ordinary billed selected (model.covers found)
  exact Estimate.funded cov (Nat.le_trans (cov.required fits) enough)

end Installed

end Omegyu.Compile
