import Omegyu.Compile.Resources.Build
import Omegyu.Compile.Resources.Index

/-!
# Inferring certified deployment and call budgets

Only user-specified ceilings appear in the input. A successful result binds
the complete, unconditional inventory to the actual compiler output.
-/

namespace Omegyu

open Evm.Gas

namespace Resources

/-- A numeric field left blank is inferred. Keep literal notation local
to declarations so arbitrary optional numbers retain their usual meaning. -/
structure Ceiling (α : Type) where
  value : Option α := none
  deriving Repr

instance : Coe α (Ceiling α) := ⟨fun x => ⟨some x⟩⟩
instance (n : Nat) : OfNat (Ceiling Nat) n := ⟨⟨some n⟩⟩

def Ceiling.total (n : Nat) : Ceiling GasLimit := ⟨some (.total n)⟩
def Ceiling.plusCalls (n : Nat) : Ceiling GasLimit := ⟨some (.plusCalls n)⟩

structure Limits where
  gas : Ceiling GasLimit := {}
  memory : Ceiling Nat := {}
  stack : Ceiling Nat := {}
  deriving Repr

def Limits.total (gas : Nat) : Limits := { gas := .total gas }
def Limits.plusCalls (localGas : Nat) : Limits := { gas := .plusCalls localGas }

def Limits.fill (l : Limits) (estimate : Budget) : Budget :=
  ⟨l.gas.value.getD estimate.gas, l.memory.value.getD estimate.memory,
    l.stack.value.getD estimate.stack⟩

/-- Every field chosen by the author appears in the certified table. -/
def Limits.Matches (l : Limits) (b : Budget) : Prop :=
  (∀ g ∈ l.gas.value, b.gas = g) ∧ (∀ n ∈ l.memory.value, b.memory = n) ∧ (∀ n ∈ l.stack.value, b.stack = n)

instance (l : Limits) (b : Budget) : Decidable (l.Matches b) := by
  unfold Limits.Matches
  infer_instance

theorem Limits.matches_fill (l : Limits) (b : Budget) : l.Matches (l.fill b) := by
  rcases l with ⟨⟨g⟩, ⟨m⟩, ⟨s⟩⟩
  cases g <;> cases m <;> cases s <;> simp [Matches, fill]

/-- The constructor is distinct from the empty-calldata receiver. -/
inductive Cap where
  | method (sig : Sig) (limits : Limits)
  | receive (limits : Limits)
  | short (limits : Limits)
  | unknown (limits : Limits)
  | deploy (limits : Limits)
  deriving Repr

def Cap.route (c : Contract) : Cap → Option Route
  | .method sig _ => some (.method sig)
  | .receive _ => some .receive
  | .short _ => some (.short c.receive.isNone)
  | .unknown _ => some (.unknown (c.methods.map Method.selector))
  | .deploy _ => none

def Cap.limits : Cap → Limits
  | .method _ l | .receive l | .short l | .unknown l | .deploy l => l

def Cap.honored (cap : Cap) (c : Contract) (rules : List Rule) (deployment : Budget) : Prop :=
  match cap.route c with
  | none => cap.limits.Matches deployment
  | some r => ∃ rule ∈ rules, rule.route = r ∧ cap.limits.Matches rule.budget

instance (cap : Cap) (c : Contract) (rules : List Rule) (deployment : Budget) :
    Decidable (cap.honored c rules deployment) := by
  unfold Cap.honored
  split <;> infer_instance

def Index.limits {c : Contract} {caps : List Cap} (i : Index (Cap.route c) caps)
    (r : Option Route) : Limits :=
  (i.table[r]?.map Cap.limits).getD {}

def Index.honors {rules : List Rule} (i : Index Rule.route rules)
    (c : Contract) (deployment : Budget) (cap : Cap) : Bool :=
  match cap.route c with
  | none => decide (cap.limits.Matches deployment)
  | some key => i.table[key]?.any fun r => decide (cap.limits.Matches r.budget)

theorem Index.honored {rules : List Rule} {c : Contract} {deployment : Budget}
    {cap : Cap} {i : Index Rule.route rules} (ok : i.honors c deployment cap) :
    cap.honored c rules deployment := by
  unfold honors at ok
  unfold Cap.honored
  split at ok <;> rename_i eq
  · exact of_decide_eq_true ok
  · rename_i key
    cases hit : i.table[key]? with
    | none => rw [hit] at ok; contradiction
    | some r =>
      rw [hit] at ok
      have found := (i.exact _ _).mp hit
      exact ⟨r, found.1, found.2, of_decide_eq_true ok⟩

end Resources

open Resources

namespace Compile

structure Certified (c : Contract) (caps : List Cap) (calls : Calls) (fuel : Nat) (share : Bool) where
  plan : c.ResourcePlan
  build : Checked plan calls.replies fuel share
  creation : build.Creation
  unique : (caps.map (Cap.route c)).Nodup
  honored : ∀ cap ∈ caps, cap.honored c plan.rules creation.budget

variable {c : Contract} {caps : List Cap} {calls : Calls} {fuel : Nat} {share : Bool}

/-- Choose the execution environment after certification. Reuse the
original bytes, runtime report, constructor estimate and declared limits. -/
def Certified.forCalls (release : Certified c caps calls fuel share) (other : Calls)
    (same : calls.replies.bound = other.replies.bound := by rfl) :
    Certified c caps other fuel share where
  plan := release.plan
  build := release.build.forReplies other.replies same
  creation := {
    cost := release.creation.cost
    estimated := (congrFun (Stack.checked_eq same
      (Stack.image release.build.program.creation) fuel) { input := Route.receive.input }).symm.trans
        release.creation.estimated
    capacity := release.creation.capacity
    budget := release.creation.budget
    fits := release.creation.fits }
  unique := release.unique
  honored := release.honored

/-- This is the same budget consumed by Checked.deploy_calls_sound. -/
def Certified.deployment (release : Certified c caps calls fuel share) : Budget :=
  release.creation.budget

/-- The constructor's grant covers its work, children and code deposit.
An additive limit takes actual child spend as an argument. -/
theorem Certified.creation_grant (release : Certified c caps calls fuel share) {spent : Nat}
    (allowed : release.creation.cost.Allows spent) :
    release.creation.cost.localGas + spent + Deployment.deposit c release.build.program ≤
      release.deployment.gas.eval spent :=
  Deployment.grant release.creation.fits allowed (Nat.le_refl _)

/-- Specified fields are reflected in a verified per-method bound. -/
theorem Certified.method (release : Certified c caps calls fuel share)
    {sig : Sig} {l : Resources.Limits} (member : Cap.method sig l ∈ caps) :
    ∃ b, l.Matches b ∧ Bounded c release.build.program (.method sig b) calls.oracle := by
  obtain ⟨⟨r, b⟩, listed, eq, agrees⟩ := release.honored _ member
  change r = Route.method sig at eq
  subst r
  exact ⟨b, agrees, release.build.verified _ listed⟩

/-- The numerical ceilings are printable without inspecting proof fields. -/
def Certified.summary (release : Certified c caps calls fuel share) : String :=
  let line (name : String) (b : Budget) :=
    let warning := if b.gas.eval 0 > Evm.Fork.prague.fees.maxBlockGas then
      " (above the block gas ceiling)" else ""
    s!"{name}  gas {Inspector.gasTarget b.gas}{warning}, memory {b.memory}, stack {b.stack}"
  String.intercalate "\n" (line "deployment" release.deployment ::
    release.plan.rules.map fun r => line (Inspector.routeName r.route) r.budget)

/-- An unconstrained GAS operand has a 256-bit numerical upper bound.
When a total would exceed the block ceiling, report local work plus
actual child spend. Keep the original estimate for inspection. -/
def callBudget (a : Estimate) : Budget :=
  match a.budget.gas with
  | .total n =>
    if n > Evm.Fork.prague.fees.maxBlockGas then { a.budget with gas := .plusCalls a.localGas }
    else a.budget
  | .plusCalls _ => a.budget

theorem fits_callBudget (a : Estimate) : a.Fits (callBudget a) := by
  unfold callBudget
  split
  · split
    · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    · exact a.fits_budget
  · exact a.fits_budget

private def inferRule {p : Compiled} (limits : Resources.Index (Cap.route c) caps)
    (entry : ResourceEntry c p calls fuel) :
    Except String {item : Rule × Estimate //
      (inspector c p calls.replies).infer fuel item.1.route = some item.2 ∧
        item.2.Fits item.1.budget} := do
  let ceiling := limits.limits (some entry.route)
  let budget := fun (a : Estimate) => ceiling.fill (callBudget a)
  let a ← ((inspector c p calls.replies).accept fuel entry.route budget entry.estimate
    entry.inspected).mapError Inspector.Issue.message
  return ⟨(⟨entry.route, budget a.val⟩, a.val), a.property⟩

/-- Apply optional ceilings to the existing estimates. The allocation
obligation remains independent of gas, memory and stack. -/
def Build.certify (image : Build c calls fuel share) (caps : List Cap := []) :
    Except String (Certified c caps calls fuel share) := do
  let some limits := Resources.Index.create (Cap.route c) caps
    | throw "Duplicate resource limit for the same entrypoint."
  let rows ← image.entries.mapM (inferRule limits)
  let items := rows.map Subtype.val
  let rules := items.map Prod.fst
  let some index := Resources.Index.create Rule.route rules
    | throw "Duplicate resource rule."
  for cap in caps do
    if let some r := cap.route c then
      unless index.table[r]?.isSome do throw s!"No public route {Inspector.routeName r}."
  if same : rules.map Rule.route = routes c then
    let plan : c.ResourcePlan := ⟨rules, index.unique, same ▸ List.Perm.refl _⟩
    let report : (inspector c image.program calls.replies).Report fuel plan.rules := ⟨items, rfl, by
      intro item mem
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
      exact x.property⟩
    let build ← Checked.finish (plan := plan) image.compiled report
    have eq : build.program = image.program := Except.ok.inj (build.compiled.symm.trans image.compiled)
    let init ← build.creationFrom image.constructorCost (by rw [eq]; exact image.inspected)
      fun a => (limits.limits none).fill (callBudget a)
    if ok : caps.all (index.honors c init.budget) then
      return ⟨plan, build, init, limits.unique, fun cap mem =>
        Resources.Index.honored (List.all_eq_true.mp ok cap mem)⟩
    else throw "Could not match all requested limits."
  else throw "Expected each public route in dispatch order."

end Compile

/-- Require uniform ceilings for every dispatch route and deployment.
An unknown estimate cannot discharge a requested budget. -/
def Contract.certify (c : Contract) (caps : List Cap := []) (calls : Compile.Calls := .prague)
    (fuel : Nat := 1024) (share : Bool := true) :
    Except String (Compile.Certified c caps calls fuel share) := do
  (← c.build calls fuel share).certify caps

end Omegyu
