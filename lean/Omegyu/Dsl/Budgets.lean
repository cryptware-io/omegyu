import Lean.Elab.Tactic
import Lean.Meta.Eval
import Omegyu.Check.Reduction
import Omegyu.Compile.Resources.Frozen

/-!
# Declaring resource limits

A uniform build infers omitted limits and checks allocation safety.
A method schedule checks each listed equation against the compiled bytes.
For a standalone theorem on literal bytes, the elaborator proposes the image
and the kernel checks its bounds.
-/

namespace Omegyu

namespace Compile

variable {c : Contract}

/-- Direct evidence and automatic inference establish the same property. -/
structure BudgetImage (plan : c.ResourcePlan) (calls : Calls) (fuel : Nat) (share : Bool) where
  program : Compiled
  verified : ∀ other : Calls, calls.replies.bound = other.replies.bound →
    Verified plan program other.oracle

private def BudgetImage.ofReport {plan : c.ResourcePlan} {calls : Calls} {fuel : Nat} {share : Bool}
    (image : Compiled) (report : (inspector c image calls.replies).Report fuel plan.rules) :
    BudgetImage plan calls fuel share :=
  ⟨image, fun other same => (report.forReplies other.replies same).verified _⟩

private def BudgetImage.inferred {plan : c.ResourcePlan} {calls : Calls} {fuel : Nat} {share : Bool}
    (image : Compiled)
    (ok : ((inspector c image calls.replies).verify plan fuel).isOk = true) :
    BudgetImage plan calls fuel share :=
  ofReport image (Inspector.requireReport _ ok)

private structure ProposalData where
  runtime : ByteArray
  creation : ByteArray
  budgets : List Evm.Gas.Budget

private abbrev Proposal := Except String ProposalData

private def propose (c : Contract) (plan : c.ResourcePlan) (calls : Calls)
    (fuel : Nat) (share : Bool) : Proposal := do
  let build ← plan.compile calls fuel share
  return ⟨build.program.runtime, build.program.creation, plan.rules.map (·.budget)⟩

open Lean Elab Tactic Meta

/-- Runtime evaluation supplies data for a term, never a proof. -/
private unsafe def proposeUnsafe (e : Lean.Expr) : MetaM Proposal :=
  evalExpr Proposal (mkConst ``Proposal) e

@[implemented_by proposeUnsafe]
private opaque proposeImage (e : Lean.Expr) : MetaM Proposal

private def ProposalData.program (data : ProposalData) : TacticM (TSyntax `term) := do
  let code ← Check.byteLiteral data.runtime
  let init ← Check.byteLiteral data.creation
  `(({ runtime := $code, creation := $init,
       nonempty := by decide +kernel, allowed := by decide +kernel } : Compiled))

elab "certify_budgets" : tactic => Derived.guard <| withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOfArity ``BudgetImage 5 do
    throwError "expected a resource declaration"
  let request := mkAppN (mkConst ``propose) target.getAppArgs
  if request.hasFVar || request.hasMVar then
    throwError "automatic budgeting needs a closed plan. Supply evidence for symbolic limits."
  let result ← proposeImage request
  let data ← match result with
    | .error msg => throwError msg
    | .ok pair => pure pair
  let program ← data.program
  evalTactic (← `(tactic| refine BudgetImage.inferred $program ?_))
  evalTactic (← `(tactic| decide +kernel))

/-- A diagnostic at the declaration site. The compiled term still runs
the proof-producing function, including when it is used in a build tool. -/
private def preview {caps : List Resources.Cap} {calls : Calls} {fuel : Nat} {share : Bool}
    (result : Except String (Certified c caps calls fuel share)) : Proposal := do
  let release ← result
  return ⟨release.build.program.runtime, release.build.program.creation, release.plan.rules.map (·.budget)⟩

private def problem {α : Type u} (result : Except String α) : Option String :=
  match result with
  | .error reason => some reason
  | .ok _ => none

private unsafe def diagnoseUnsafe (e : Lean.Expr) : MetaM (Option String) :=
  evalExpr (Option String) (mkApp (mkConst ``Option [0]) (mkConst ``String)) e

@[implemented_by diagnoseUnsafe]
private opaque diagnose (e : Lean.Expr) : MetaM (Option String)

private def checkedTerm (stx : TSyntax `term) : TermElabM Lean.Expr := do
  let result ← Term.elabTermAndSynthesize stx none
  let result ← instantiateMVars result
  if result.hasSorry then throwAbortTerm
  if result.hasMVar || result.hasFVar then
    throwError "For computed inputs, use the underlying function and handle the Except result."
  let check ← mkAppM ``problem #[result]
  if let some reason ← diagnose check then throwError reason
  return result

/-- Check each declared limit. By default, infer uniform limits for all other entries. -/
elab "certify_contract " contract:term:max args:(ppSpace Parser.Term.argument)* : term => do
  let args : TSyntaxArray `term := args.map fun a => ⟨a.raw⟩
  checkedTerm (← `(Contract.certify $contract $args*))

/-- Pin the coefficients of each listed method equation. -/
elab "certify_equations " contract:term:max args:(ppSpace Parser.Term.argument)* : term => do
  let args : TSyntaxArray `term := args.map fun a => ⟨a.raw⟩
  let source ← Term.elabTermAndSynthesize contract none
  let type ← inferType source
  let value ← Term.exprToSyntax source
  if ← isDefEq type (← mkAppM ``Except #[mkConst ``String, mkConst ``Contract]) then
    checkedTerm (← `(Contract.certifyLinked $value $args*))
  else
    checkedTerm (← `(Contract.certifyEquations $value $args*))

/-- Infer the coefficients over an ABI domain without choosing a world. -/
macro "#gas_equation " contract:term:max sig:term:max " for " sizes:term:max
    args:(ppSpace Parser.Term.argument)* : command => do
  let args : TSyntaxArray `term := args.map fun a => ⟨a.raw⟩
  let name := quote (sig.raw.reprint.getD "sig").trimAscii.toString
  let domain := quote (sizes.raw.reprint.getD "sizes").trimAscii.toString
  `(#eval show IO Unit from do
      let image ← IO.ofExcept (Compilation.create $contract true)
      IO.println (← IO.ofExcept (image.sizeEquation $sig $sizes $name $domain $args*)))

/-- Print the coefficients for a method before freezing them. -/
macro "#gas_equation " contract:term:max sig:term:max args:(ppSpace Parser.Term.argument)* : command => do
  let args : TSyntaxArray `term := args.map fun a => ⟨a.raw⟩
  let name := quote (sig.raw.reprint.getD "sig").trimAscii.toString
  `(#eval show IO Unit from do
      let image ← IO.ofExcept (Contract.build $contract $args*)
      IO.println (← IO.ofExcept (image.equation $sig $name)))

/-- Check a size-dependent formula at the declaration site. -/
elab "certify_method " contract:term:max args:(ppSpace Parser.Term.argument)* : term => do
  let args : TSyntaxArray `term := args.map fun a => ⟨a.raw⟩
  checkedTerm (← `(Contract.certifyMethod $contract $args*))

/-- Report a failed link at its declaration. The term still returns
the checked result, so diagnosis never supplies proof evidence. -/
elab "certify_links " setup:term : term => checkedTerm setup

/-- Print the inferred equation as Lean source. Paste it after the maximum
in a `certify_method` declaration to keep those ceilings across builds. -/
macro "#gas_bound " contract:term:max args:(ppSpace Parser.Term.argument)* : command => do
  let args : TSyntaxArray `term := args.map fun a => ⟨a.raw⟩
  `(#eval show IO Unit from do
      let release ← IO.ofExcept (Contract.certifyMethod $contract $args*)
      IO.println release.summary)

end Compile

/-- A complete route inventory and resource proof for its bytecode. -/
structure Contract.Budgets (c : Contract) (calls : Compile.Calls := .prague)
    (fuel : Nat := 1024) (share : Bool := true) extends c.ResourcePlan where
  evidence : Compile.BudgetImage toResourcePlan calls fuel share := by certify_budgets

namespace Contract.Budgets

variable {c : Contract} {calls : Compile.Calls} {fuel : Nat} {share : Bool}

/-- Explicit or computed tables pass the same checks and yield the
same proof-bearing type as a static declaration. -/
def check (c : Contract) (rules : List Resources.Rule) (calls : Compile.Calls := .prague)
    (fuel : Nat := 1024) (share : Bool := true) : Except String (c.Budgets calls fuel share) := do
  let some plan := ResourcePlan.check c rules | throw "Expected each public route exactly once."
  let build ← plan.compile calls fuel share
  return ⟨plan, Compile.BudgetImage.ofReport build.program build.report⟩

/-- Rebuild with the selected settings and check byte-for-byte identity
before handing the user the compiler-indexed certificate. -/
def compile (b : c.Budgets calls fuel share) :
    Except String (Compile.Checked b.toResourcePlan calls.replies fuel share) := do
  let build ← b.toResourcePlan.compile calls fuel share
  unless build.program.runtime == b.evidence.program.runtime &&
      build.program.creation == b.evidence.program.creation do
    throw "Emitted bytes differ from the certified image."
  return build

end Contract.Budgets

namespace Compile

open Lean Meta Elab Tactic

private def budgetLiteral (b : Evm.Gas.Budget) : TacticM (TSyntax `term) := do
  let num (n : Nat) := Syntax.mkNumLit (toString n)
  let gas ← match b.gas with
    | .total n => `(Evm.Gas.GasLimit.total $(num n))
    | .plusCalls n => `(Evm.Gas.GasLimit.plusCalls $(num n))
  `(Evm.Gas.Budget.mk $gas $(num b.memory) $(num b.stack))

/-- Optional standalone evidence about literal bytes. The generated
table, inventory and proof are checked in the kernel independently of
the evaluation used to print the literals. -/
elab "certify_image " result:term : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  unless goal.isAppOfArity ``Contract.Budgets 4 do throwError "expected Contract.Budgets"
  let term ← Term.elabTermAndSynthesize result none
  let check ← mkAppM ``preview #[term]
  let #[c', _, calls', fuel', share', _] := check.getAppArgs | throwError "expected a certified build"
  unless ← isDefEq (mkAppN (mkConst ``Contract.Budgets) #[c', calls', fuel', share']) goal do
    throwError "the certified build uses another contract or different settings"
  let data ← match ← proposeImage check with
    | .error reason => throwError reason
    | .ok data => pure data
  let contract ← Term.exprToSyntax c'
  let program ← data.program
  let budgets ← data.budgets.toArray.mapM budgetLiteral
  evalTactic (← `(tactic| refine {
    rules := List.zipWith Resources.Rule.mk (Resources.routes $contract) [$[$budgets],*]
    evidence := BudgetImage.inferred $program ?_ }))
  evalTactic (← `(tactic| decide +kernel))

end Compile
end Omegyu
