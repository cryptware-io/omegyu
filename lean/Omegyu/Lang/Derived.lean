import Lean.Elab.Tactic.Basic
import Lean.Elab.SyntheticMVars
import Lean.Meta.Eval
import Lean.Meta.Tactic.Cases

/-!
# Evidence a function derives for its author

A function that assembles a contract takes most of its evidence as default
arguments, which tactics derive. Lean runs those tactics last, in the order
it met them. A default can then run before another default that determines
part of its goal. After a mistake in one argument, every default whose goal
mentions that argument fails in turn, and the failures bury the mistake.

`derived tac` first runs the pending defaults that the goal waits for, then
`tac`. It adds no proof of its own: a goal is proved by `tac` or not at all.

- A goal that mentions an error which Lean has reported stays unproved
  without a second message. Lean rejects the declaration for the error.
- A goal with a part that nothing determines is still tried, because `tac`
  may not need that part. When `tac` does not prove it, the goal stays
  unproved. Lean rejects the term and says which part is unknown, or gives
  the message registered here.
- A goal that `tac` finds false is reported in the author's terms when its
  predicate has an explanation: `@[explains P]` marks the function that
  says why `P` fails. The function is evaluated for the message alone.
- A failure of `tac` is the one message. Lean's notice that it could not
  synthesize a default for a parameter is left out, because it names
  evidence that the author never wrote. The goal is then given up as Lean
  gives up the goal of every failed tactic, with the error on record.

A declaration that Lean accepts therefore holds the terms that the tactics
built, which the kernel checks as it checks any other. `derived tac`
accepts what `tac` alone accepts.
-/

namespace Omegyu.Derived

open Lean Meta Elab Term Tactic

/-! ## Why a goal is false -/

/-- The functions that say why a predicate fails, by the predicate's name. -/
initialize explainers : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun map (predicate, explainer) => map.insert predicate explainer
    addImportedFn := fun modules =>
      modules.foldl (init := {}) fun map entries =>
        entries.foldl (init := map) fun map (predicate, explainer) => map.insert predicate explainer
  }

/-- Whether a function can explain a predicate: it returns a `String` and
takes the predicate's arguments in order, or, for a relation, the list in
which `List.Pairwise` fails. -/
private def explainsPredicate (predicate explainer : Name) : MetaM Bool := do
  let info ← getConstInfo explainer
  unless info.levelParams.isEmpty && (← getConstInfo predicate).levelParams.isEmpty do
    return false
  forallTelescope info.type fun args said => do
    unless said.isConstOf ``String do return false
    let stated (claim : MetaM Expr) : MetaM Bool := do
      try
        let claim ← claim
        check claim
        return (← whnf (← inferType claim)).isProp
      catch _ => return false
    stated (pure (mkAppN (mkConst predicate) args)) <||>
      (pure (args.size == 1) <&&> stated (mkAppM ``List.Pairwise #[mkConst predicate, args[0]!]))

/-- `@[explains P] def why … : String` says, for an author, why `P` is
false: what is at fault and what to change. It takes the arguments of `P`
in order and returns nothing when it finds no fault. For a relation `R`,
it takes the list in which `List.Pairwise R` fails. -/
syntax (name := explains) "explains " ident : attr

initialize registerBuiltinAttribute {
  name := `explains
  descr := "what a derived default reports when the predicate is false"
  add := fun explainer stx kind => do
    unless kind == .global do throwError "`explains` applies to a whole project."
    let predicate ← realizeGlobalConstNoOverloadWithInfo stx[1]
    unless ← (explainsPredicate predicate explainer).run' do
      throwError "An explanation of `{predicate}` returns a `String` and takes the arguments \
        of `{predicate}` in order, or the list in which the relation fails pairwise."
    modifyEnv (explainers.addEntry · (predicate, explainer))
}

private unsafe def sayUnsafe (e : Expr) : MetaM String :=
  evalExpr String (mkConst ``String) e

@[implemented_by sayUnsafe] private opaque sayCompiled (e : Expr) : MetaM String

/-- What a `String` term evaluates to, when it is closed, evaluates and
says something. -/
def say? (e : Expr) : MetaM (Option String) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasExprMVar then return none
  try
    let text ← sayCompiled e
    return if text.isEmpty then none else some text
  catch _ => return none

/-- Why a goal is false, when the function registered for its predicate
says. A relation over a list is explained by the relation's function. -/
def reason? (type : Expr) : MetaM (Option String) := do
  let type := type.consumeMData
  let (head, args) := match_expr type with
    | List.Pairwise _ relation list => (relation.getAppFn, #[list])
    | _ => (type.getAppFn, type.getAppArgs)
  let .const predicate _ := head | return none
  let some explainer := (explainers.getState (← getEnv)).find? predicate | return none
  say? (mkAppN (mkConst explainer) args)

/-- A term on one line, for a message that names it within a sentence. Lean
would otherwise break the term where the sentence passes the line width. -/
def inline (e : Expr) : MetaM MessageData :=
  return (← ppExpr e).pretty (width := 100000)

/-- The first two elements of a list, in order, that a test finds at fault:
what `List.Pairwise` of the test's negation fails on. -/
def firstPair {α : Type} (bad : α → α → Bool) : List α → Option (α × α)
  | [] => none
  | a :: rest =>
    match rest.find? (bad a) with
    | some b => some (a, b)
    | none => firstPair bad rest

/-- The first element of one list and of another that a test finds at fault. -/
def firstAcross {α β : Type} (bad : α → β → Bool) (as : List α) (bs : List β) : Option (α × β) :=
  as.findSome? fun a => (bs.find? (bad a)).map fun b => (a, b)

/-! ## Running a default -/

/-- Where a default that another one starts early finds that its term
reports errors: the key holds the default's goal. Lean's record of a
pending tactic is forgotten before the tactic runs. No `set_option`
reaches a key that is not registered. -/
private def reportsKey : Name := `Omegyu.Derived.reports

/-- Whether the term that a default belongs to reports the default's
failure as an error, or throws it to a caller that asked for failures, as
`fail_if_success` does around the term. Lean recorded which when it met
the default, and decides by that record itself. -/
private def reportsErrors (goal : MVarId) : TermElabM Bool := do
  match ← getSyntheticMVarDecl? goal with
  | some { kind := .tactic _ saved (.autoParam ..) _, .. }
  | some { kind := .tactic _ saved (.fieldAutoParam ..) _, .. } => return saved.errToSorry
  | _ => return (← getOptions).get reportsKey Name.anonymous == goal.name

/-- Run the pending tactic of a metavariable now, at most once. -/
private def runPending (mvarId : MVarId) : TermElabM Unit := do
  let some decl ← getSyntheticMVarDecl? mvarId | return
  let .tactic code saved kind _ := decl.kind | return
  -- Forget it first, so that a default it starts in turn cannot start it again.
  modify fun s => { s with syntheticMVars := s.syntheticMVars.erase mvarId }
  let reports := saved.errToSorry && kind matches .autoParam .. | .fieldAutoParam ..
  let note (options : Options) : Options :=
    if reports then options.set reportsKey mvarId.name else options.erase reportsKey
  withRef decl.stx <| withSavedContext saved <| withOptions note <| runTactic mvarId code kind

/-- The goal as far as elaboration has determined it. -/
private def statement (goal : MVarId) : MetaM Expr := do
  instantiateMVars (← goal.getType)

/-- The defaults of functions and structures that still wait, oldest first. -/
private def pendingDefaults : TermElabM (Array MVarId) := do
  let mut found : Array (Nat × MVarId) := #[]
  for (mvarId, decl) in (← get).syntheticMVars.toList do
    if let .tactic _ _ kind _ := decl.kind then
      if kind matches .autoParam .. | .fieldAutoParam .. then
        found := found.push ((← mvarId.getDecl).index, mvarId)
  return (found.qsort (·.1 < ·.1)).map (·.2)

/-- Determine the goal: run the tactics it mentions, then the other
defaults for as long as a part of it is unknown. -/
private def settle (goal : MVarId) : TermElabM Expr := do
  let mut type ← statement goal
  for mvarId in ← getMVars type do
    runPending (← getDelayedMVarRoot mvarId)
  type ← statement goal
  if type.hasExprMVar then
    for mvarId in ← pendingDefaults do
      unless type.hasExprMVar do break
      runPending mvarId
      type ← statement goal
  return type

/-- Leave an incomplete goal unproved. Lean rejects a term with an unproved
part. It says why itself when it knows which part of the goal is unknown.
Otherwise it gives the message registered here. -/
private def leaveOpen (goal : MVarId) (type : Expr) : TermElabM Unit := do
  let hole ← mkFreshExprMVar type
  let reported := (← get).mvarErrorInfos.map (·.mvarId)
  unless ← (← getMVars type).anyM fun unknown => return reported.contains unknown do
    registerMVarErrorCustomInfo hole.mvarId! (← getRef)
      m!"Could not derive this default, because a part of its goal is not determined:\
        {indentExpr type}"
  goal.assign hole

/-- Whether the goal mentions a term that Lean put in place of an error it
has reported. Lean marks such a term, and the report is on record. -/
private def failedBefore (type : Expr) : TermElabM Bool :=
  pure type.hasSyntheticSorry <&&> MonadLog.hasErrors

/-- The failure of a default, as the explanation of its goal's predicate
when the predicate has one. -/
private def explained (goal : MVarId) (failure : Exception) : TacticM Exception := do
  let some reason ← reason? (← statement goal) | return failure
  return .error (← getRef) m!"{reason}"

/-- Report why a default failed and give its goal up, as Lean gives up the
goal of every tactic that failed: the error is on record, so Lean rejects
the declaration. Lean would otherwise report first that it could not
synthesize a default for a parameter, which is evidence that the author
never wrote.

The report ends as Lean's own tactics end after an error they logged. A
tactic around this one, such as `first`, still sees a failure, and takes
the report back when it tries its next alternative. Where the term's
caller asked for failures in place of reports, the failure is thrown, as
Lean throws it. -/
private def reject (goal : MVarId) (reports : Bool) (failure : Exception) : TacticM Unit := do
  let .error .. := failure | throw failure
  unless reports do throw failure
  logException failure
  admitGoal goal
  replaceMainGoal []
  throwAbortTactic

/-- Run a default proof once the goal is as complete as elaboration makes
it. With `complete`, the pending defaults that the goal waits for run
first. Without it the proof determines the unknown part itself.

`prove` then runs unchanged, and a goal that it proves holds the term that
it built. A goal that stays unproved ends in Lean rejecting the declaration
for one error:

- After a reported error in the goal, the goal is given up without a second
  message, as Lean gives up a goal whose tactic failed.
- When `prove` does not prove a goal that still has an unknown part, the
  goal is left unproved, so that Lean reports the unknown part.
- When `prove` fails, or leaves a part of the goal, the failure is the one
  message: the explanation of the goal's predicate when it has one. -/
def guard (prove : TacticM Unit) (complete : Bool := true) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let reports ← reportsErrors goal
  -- A default that this one starts must not start this one again.
  modifyThe Term.State fun s => { s with syntheticMVars := s.syntheticMVars.erase goal }
  let type ← if complete then withoutTacticIncrementality true (settle goal) else statement goal
  if ← failedBefore type then
    admitGoal goal
    replaceMainGoal []
  else if complete && type.hasExprMVar then
    -- The proof may not need the unknown part.
    let saved ← Tactic.saveState
    let proved ← try
        withoutRecover prove
        pure (← getUnsolvedGoals).isEmpty
      catch _ => pure false
    unless proved do
      saved.restore
      leaveOpen goal type
      replaceMainGoal []
  else
    try
      focus do
        prove
        let rest ← getUnsolvedGoals
        unless rest.isEmpty do throwError "unsolved goals\n{goalsToMessageData rest}"
    catch failure => reject goal reports (← explained goal failure)

/-! ## Where a term reports errors

Lean records, for each default and tactic block, whether the term that it
belongs to reports a failure and goes on, or throws it to a caller that
tries something else. The record is wrong in two cases, and a failure is
then thrown where it should be reported, behind Lean's notice about the
parameter:

- Lean postpones a term whose type it does not know yet, such as a field of
  `a ++ b`, and elaborates it again later. One of the later attempts turns
  errors into failures so that it can be repeated. The defaults of a term
  that this attempt elaborates keep that setting.
- Lean elaborates each reading of an ambiguous notation, such as `{}`, with
  errors as failures, to choose the reading that elaborates. The defaults
  of the chosen reading keep that setting. -/

/-- Whether an error in the term `stx` is reported where the term is
elaborated. An attempt that repeats a postponed term is recognized by the
record of that term, which holds the setting of the term's own context. -/
private def reportsAt (stx : Syntax) : TermElabM Bool := do
  let context ← read
  if context.errToSorry then return true
  -- Lean repeats postponed terms with errors as failures only where it postpones no more.
  if context.mayPostpone then return false
  let some range := stx.getRange? | return false
  return (← get).syntheticMVars.toList.any fun (_, decl) =>
    match decl.kind, decl.stx.getRange? with
    | .postponed saved, some whole =>
      saved.errToSorry && whole.start ≤ range.start && range.stop ≤ whole.stop
    | _, _ => false

/-- Elaborate the term `stx`. Where an error in the term is reported, the
defaults and tactic blocks that the elaboration leaves pending then report
their failure too. Nothing else about them changes, and a term whose
caller asked for failures is left as Lean elaborates it. -/
def reporting (stx : Syntax) (elaborate : TermElabM Expr) : TermElabM Expr := do
  unless ← reportsAt stx do return ← elaborate
  let known := (← get).syntheticMVars
  let term ← elaborate
  -- The pending goals are listed newest first.
  for mvarId in (← get).pendingMVars do
    if known.contains mvarId then break
    let some decl ← getSyntheticMVarDecl? mvarId | continue
    let .tactic code saved kind delayed := decl.kind | continue
    if saved.errToSorry then continue
    let kind := SyntheticMVarKind.tactic code { saved with errToSorry := true } kind delayed
    modify fun s => { s with syntheticMVars := s.syntheticMVars.insert mvarId { decl with kind } }
  return term

/-- If reduction stops at a choice of implementation, check each constructor
of the Lean enumeration separately. Contract arguments are expressions, so
they never participate in this split. Try the unsplit goal first to share
proofs that do not depend on the choice. -/
def byChoices (prove : TacticM Unit) : TacticM Unit := do
  let rec solve (remaining : Nat) : TacticM Unit := withMainContext do
    let goal ← getMainGoal
    let current ← Tactic.saveState
    Tactic.tryCatch (withoutRecover do
      prove
      unless (← getUnsolvedGoals).isEmpty do throwError "incomplete proof") fun failure => do
      current.restore
      let remaining + 1 := remaining | throw failure
      let target ← instantiateMVars (← goal.getType)
      for id in (collectFVars {} target).fvarIds do
        if ← id.isLetVar then continue
        let .const name _ ← whnf (← id.getType) | continue
        unless ← isEnumType name do continue
        let branches ← goal.cases id
        for branch in branches do
          setGoals [branch.mvarId]
          solve remaining
        setGoals []
        return
      throw failure
  focus do solve (← getLCtx).numIndices

end Omegyu.Derived

open Lean.Elab.Tactic in
/-- Retry a structural check under each value of an open Lean enumeration. -/
elab "check_choices " proof:tacticSeq : tactic =>
  Omegyu.Derived.byChoices (evalTactic proof)

/-- `derived tac` proves a default argument with `tac`, once elaboration
has completed its goal. After a reported error in another argument it stays
quiet, so the error is the only message and the declaration is rejected for
it. When `tac` fails, its error is the only message, or the explanation of
the goal's predicate if it has one. It proves nothing itself. -/
syntax (name := Omegyu.Derived.derived) "derived " tacticSeq : tactic

open Lean Elab Tactic in
@[tactic Omegyu.Derived.derived] def Omegyu.Derived.evalDerived : Tactic := fun stx =>
  Omegyu.Derived.guard (evalTactic stx[1])

/-- `refuse "message"` fails with the message alone. As the last
alternative of a default proof it tells an author what to change, without
the goal, which is evidence the author never wrote. -/
elab "refuse " message:str : tactic => throwError message.getString
