import Omegyu.Lang.Curried
import Omegyu.Std.Immutable

/-!
# Restricting external effects

A surface admits typed calls by destination, value and signature, including
the call convention. A method override replaces the fallback using the
actual incoming arguments. A gas cap changes the request but grants no new
permissions. The proof covers both branches, every loop iteration
and all continuations. Raw mutable calls, delegation, creation and plain ether
sends have no introduction rule. A constructor may have its own surface.
-/

namespace Omegyu

structure Surface where
  methodsAllowed : Address → U256 → Sig → Prop := fun _ _ _ => False
  reads : Address → Prop := fun _ => False

def Surface.methods (target : Address) (methods : List Sig) : Surface where
  methodsAllowed to value sig := to = target ∧ value = 0 ∧ sig ∈ methods

/-- Combine permissions without sharing destinations between operations. -/
instance : Union Surface where
  union a b := {
    methodsAllowed := fun to value sig =>
      a.methodsAllowed to value sig ∨ b.methodsAllowed to value sig
    reads := fun to => a.reads to ∨ b.reads to }

def Surface.readOnly (targets : List Address) : Surface where
  reads to := to ∈ targets

/-- Evidence over the statements actually evaluated, with immutable values
fixed by the executing image. -/
inductive Stmt.Limited {ι : Operand} (c : Context) (allows : Surface) :
    {τ : Ty} → Stmt Ty.denote ι τ → Prop where
  | ret {τ} (e : Expr Ty.denote τ) : Limited c allows (.ret e)
  | image {τ} {k : ι.ty.denote → Stmt Ty.denote ι τ} :
    Limited c allows (k (ι.ty.decode c.immutables)) →
    Limited c allows (.bind .immutable k)
  | bind {σ τ} {x : Stmt Ty.denote ι σ} {k : σ.denote → Stmt Ty.denote ι τ} :
    Limited c allows x → (∀ v, Limited c allows (k v)) → Limited c allows (.bind x k)
  | ite {τ} {b : Expr Ty.denote .bool} {t e : Stmt Ty.denote ι τ} :
    Limited c allows t → Limited c allows e → Limited c allows (.ite b t e)
  | load {τ} (r : Ref Ty.denote (.value τ)) : Limited c allows (.load r)
  | store {τ} (r : Ref Ty.denote (.value τ)) (v : Expr Ty.denote τ) : Limited c allows (.store r v)
  | revert {τ} (e : ErrorDecl) (xs : Args Ty.denote e.params) :
    Limited c allows (.revert (τ := τ) e xs)
  | panic {τ} (code : Nat) : Limited c allows (.panic (τ := τ) code)
  | emit (e : EventDecl) (xs : Args Ty.denote e.params) : Limited c allows (.emit e xs)
  | loop {σ} {n : Expr Ty.denote .u256} {init : Expr Ty.denote σ}
      {body : U256 → σ.denote → Stmt Ty.denote ι σ} :
    (∀ i acc, Limited c allows (body i acc)) → Limited c allows (.loop n init body)
  | call {gas : CallGas} {target : Expr Ty.denote .address} {sig : Sig} {ether : Ether Ty.denote sig.mutability}
      {xs : Args Ty.denote sig.params} :
    (∀ to value, target.eval c = .ok to → ether.eval c = .ok value → allows.methodsAllowed to value sig) →
    Limited c allows (.call target sig ether xs gas)
  | staticCall {gas : CallGas} {target : Expr Ty.denote .address} {data : Expr Ty.denote .bytes} :
    (∀ to, target.eval c = .ok to → allows.reads to) →
    Limited c allows (.staticCall (target, data, ()) gas)
  | immutable : Limited c allows .immutable
  | calldata : Limited c allows .calldata
  | hasCode (account : Expr Ty.denote .address) : Limited c allows (.hasCode account)
  | balance (account : Expr Ty.denote .address) : Limited c allows (.balance account)

/-- Close a call to a known destination without unfolding argument encoding. -/
theorem Stmt.Limited.known {ι : Operand} {gas : CallGas} {target : Expr Ty.denote .address}
    {sig : Sig} {ether : Ether Ty.denote sig.mutability} {xs : Args Ty.denote sig.params}
    {c : Context} {allows : Surface} {to : Address} {value : U256}
    (dest : target.eval c = .ok to) (wei : ether.eval c = .ok value)
    (permitted : allows.methodsAllowed to value sig) :
    Limited (ι := ι) c allows (.call target sig ether xs gas) := by
  apply call
  intro a n ha hn
  rw [dest] at ha
  rw [wei] at hn
  cases ha
  cases hn
  exact permitted

theorem Stmt.Limited.readAt {ι : Operand} {gas : CallGas} {target : Expr Ty.denote .address}
    {data : Expr Ty.denote .bytes} {c : Context} {allows : Surface} {to : Address}
    (dest : target.eval c = .ok to) (permitted : allows.reads to) :
    Limited (ι := ι) c allows (.staticCall (target, data, ()) gas) := by
  apply staticCall
  intro a ha
  rw [dest] at ha
  cases ha
  exact permitted

namespace Surface

variable {C : Contract}

/-- A method rule belongs to one installed signature. A receiver or
another entry with the same name and inputs must not share the rule. -/
structure Rule (C : Contract) (α : Type) where
  sig : Sig
  allow : α → Values.Curried sig.params Surface
  installed : sig.AnsweredBy C.methods
  unique : (C.entries.filter sig.reaches).length = 1

/-- A rule of a contract that reads the value its constructor installed. -/
abbrev Rule.Installed (C : Contract) : Type := Rule C C.immutables.host

/-- The signature selects one entry of the contract: a method answers it,
and no other entry has its name and inputs. -/
abbrev Rule.Selects (sig : Sig) (C : Contract) : Prop :=
  sig.AnsweredBy C.methods ∧ (C.entries.filter sig.reaches).length = 1

@[explains Rule.Selects] def Rule.Selects.problem (sig : Sig) (C : Contract) : String :=
  match C.methods.find? sig.reaches with
  | none =>
    s!"This override names `{sig.name}`, but the contract installs no method with that name \
      and those parameters. Name a method that the contract installs."
  | some method =>
    if method.sig = sig then
      s!"This override names `{sig.name}`, but more than one entry of the contract has that \
        name and those parameters. Name a method that no other entry shares them with."
    else
      s!"This override names `{sig.name}` with another result or mutability than the method \
        that the contract installs. Name the method by the signature of its interface."

/-- Bind the installed value first, then the method arguments in
interface order. A matching rule replaces the general permission, even
when it returns `{}`. -/
def Rule.on (sig : Sig) (allow : C.immutables.Given (Values.Curried sig.params Surface))
    (selects : Rule.Selects sig C := by
      derived first
        | exact ⟨by unfold Sig.AnsweredBy; rfl, by rfl⟩
        | refuse "Could not check that this override names one installed method of the \
            contract. Name the method by the signature of its interface, or pass `selects`.") :
    Rule.Installed C :=
  ⟨sig, allow.apply, selects.1, selects.2⟩

/-- No two rules are of one method. -/
abbrev Rule.Distinct {α : Type} (rules : List (Rule C α)) : Prop :=
  (rules.map Rule.sig).Nodup

@[explains Rule.Distinct] def Rule.Distinct.problem (C : Contract) (α : Type)
    (rules : List (Rule C α)) : String :=
  match Derived.firstPair (· == ·) (rules.map Rule.sig) with
  | some (sig, _) => s!"Two overrides name `{sig.name}`. Give each method at most one override."
  | none => ""

/-- Each entry can override the fallback once. Rule order is immaterial. -/
structure Policy (C : Contract) where
  fallback : Context → Surface := fun _ => {}
  rules : List (Rule C Context) := []
  distinct : Rule.Distinct rules := by
    derived first
      | exact of_decide_eq_true rfl
      | refuse "Could not check that each method has at most one override. List the \
          overrides, or pass `distinct`."

/-- Read the same configuration for every rule in a policy. -/
def Policy.ofInput {α : Type} (get : Context → α) (fallback : α → Surface)
    (rules : List (Rule C α)) (distinct : Rule.Distinct rules) : Policy C where
  fallback := fallback ∘ get
  rules := rules.map fun r => ⟨r.sig, r.allow ∘ get, r.installed, r.unique⟩
  distinct := by
    unfold Rule.Distinct at distinct ⊢
    rw [List.map_map]
    exact distinct

def Rule.select (sig : Sig) (args : Values sig.params) (c : Context) (fallback : Context → Surface) :
    List (Rule C Context) → Surface
  | [] => fallback c
  | r :: rs =>
    if eq : sig = r.sig then Values.apply (r.allow c) (eq ▸ args)
    else select sig args c fallback rs

def Policy.forCall (p : Policy C) (sig : Sig) (args : Values sig.params) (c : Context) : Surface :=
  Rule.select sig args c p.fallback p.rules

end Surface

/-- The constructor policy may depend on the actual constructor arguments.
Runtime policy covers every installed entry, including a receiver. -/
structure Restricted (C : Contract) (runtime : Surface.Policy C := {})
    (init : Values C.ctorParams → Context → Surface := fun _ _ => {}) : Prop where
  constructor : ∀ args c, Stmt.Limited c (init args c) (Fn.apply C.ctor args)
  entries : ∀ c, Every (fun m : Method C.immutables => ∀ args : Values m.params,
    Stmt.Limited c (runtime.forCall m.sig args c) (Fn.apply m.body args)) C.entries

/-- Keep the permissions and their evidence with the contract they cover.
Compiling the underlying contract adds no instructions for these checks. -/
structure RestrictedContract extends Contract where
  runtime : Surface.Policy toContract
  init : Values ctorParams → Context → Surface
  restricted : Restricted toContract runtime init

instance : Coe RestrictedContract Contract := ⟨RestrictedContract.toContract⟩

open Lean Meta in
/-- Follow the statement once. Only external calls need a policy proof.
An immutable bind has a more precise continuation than an ordinary bind. -/
private partial def callObligations (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  let type ← whnf (← goal.getType)
  if type.isForall then return ← callObligations (← goal.intro1P).2
  let visit (children : List MVarId) := do
    return (← children.mapM callObligations).flatten
  unless type.isAppOf ``Stmt.Limited do return ← visit (← goal.constructor)
  let st ← whnf type.getAppArgs.back!
  let some kind := st.getAppFn.constName? | return [goal]
  if kind == ``Stmt.call || kind == ``Stmt.staticCall then return [goal]
  let image ← match_expr st with
    | Stmt.bind _ _ _ _ action _ => pure ((← whnf action).isAppOf ``Stmt.immutable)
    | _ => pure false
  if image then return ← visit (← goal.applyConst ``Stmt.Limited.image)
  let ctor := Name.str ``Stmt.Limited kind.getString!
  let some (.ctorInfo _) := (← getEnv).find? ctor | return [goal]
  visit (← Structural.apply goal type ctor #[st])

/-- Try the whole permission at one destination before trying another.
This keeps the signature and the address in the same branch of a union.
Prove literal membership by position before computing signature equality. -/
syntax "prove_call_permission" (ppSpace "(" tactic ")")? : tactic
macro_rules
  | `(tactic| prove_call_permission) => `(tactic| first
    | prove_call_permission (done)
    | prove_call_permission (decide))
  | `(tactic| prove_call_permission ($finish:tactic)) => `(tactic| first
    | (refine ⟨?_, rfl, ?_⟩
       all_goals first
         | rfl
         | (repeat' first | exact List.Mem.head _ | apply List.Mem.tail
            done)
         | ($finish:tactic)
       done)
    | exact True.intro
    | (repeat' first | exact List.Mem.head _ | apply List.Mem.tail
       done)
    | (apply Or.inl; prove_call_permission ($finish))
    | (apply Or.inr; prove_call_permission ($finish))
    | ($finish:tactic))

open Lean Elab Tactic in
/-- Follow the statements of a goal stated over named proofs, then derive
the permissions for known destinations. -/
private def restrictCalls : TacticM Unit := do
  liftMetaTactic callObligations
  evalTactic (← `(tactic| all_goals first
    | apply Stmt.Limited.known <;> first | rfl | prove_call_permission
    | apply Stmt.Limited.readAt <;> first | rfl | prove_call_permission
    | skip))

open Lean Elab Tactic in
/-- Derive permissions for known destinations. Leave any outstanding
call obligations for the author to prove explicitly. -/
elab "restrict_calls" : tactic => do
  liftMetaTactic fun goal => do
    let stated ← Structural.stated goal
    goal.assign (mkMVar stated)
    return [stated]
  restrictCalls

open Lean Meta in
private def signatureName (sig : Lean.Expr) : MetaM String := do
  let .lit (.strVal name) ← whnf (mkApp (mkConst ``Sig.name) sig)
    | return "the selected method"
  return s!"`{name}`"

open Lean Meta Elab Tactic in
/-- Report the failed call instead of printing the full deployment term.
The lower-level `restrict_calls` keeps its goals for interactive proofs. -/
elab "check_call_policy" : tactic => Derived.guard do
  let policy ← getMainGoal
  let evidence ← Structural.stated policy
  replaceMainGoal [evidence]
  restrictCalls
  let goal :: _ ← getUnsolvedGoals
    | Structural.conclude policy evidence
        "Could not derive the call policy. Supply explicit evidence with `proof :=`."
  goal.withContext do
    let type ← whnf (← goal.getType)
    unless type.isAppOf ``Stmt.Limited do
      throwError "Could not derive the call policy. Supply explicit evidence with `proof :=`."
    -- The arguments are the installed operand, the context, the surface,
    -- the result type and the statement.
    let surface ← instantiateMVars type.getAppArgs[2]!
    let entry ← match_expr surface with
      | Surface.Policy.forCall _ _ sig _ _ => signatureName sig
      | _ => pure "the constructor"
    let st ← whnf type.getAppArgs.back!
    match_expr st with
    | Stmt.call _ _ _ sig _ _ _ =>
      throwError "Could not prove that {entry} may call {← signatureName sig}. \
        Check the destination, value and signature, or supply `proof :=`."
    | Stmt.staticCall _ _ _ _ =>
      throwError "Could not prove that {entry} may read this address. \
        Check the read destinations or supply `proof :=`."
    | _ =>
      throwError "Could not prove the call policy for {entry}. Check the operation or supply `proof :=`."

/-- Check all installed handlers and the constructor. Both policies deny
all calls by default. The runtime policy is a function of the value the
constructor installed: write `fun terms => .methods terms.token [...]` to
select a token from it. The binder has the type the constructor returns,
so it needs no annotation. Use `rules :=` to replace the general
permission on selected methods. Each override receives the installed
value followed by the arguments in interface order. Pass `proof :=` for a
policy that needs additional reasoning. A policy that depends on the frame
of the call is a `Surface.Policy` given to `RestrictedContract.mk`. -/
def Contract.restrict (C : Contract)
    (runtime : C.immutables.Given Surface := .const {})
    (init : Values C.ctorParams → Context → Surface := fun _ _ => {})
    (rules : List (Surface.Rule.Installed C) := [])
    (distinct : Surface.Rule.Distinct rules := by
      derived first
        | exact of_decide_eq_true rfl
        | refuse "Could not check that each method has at most one override. List the \
            overrides, or pass `distinct`.")
    (proof : Restricted C (.ofInput C.installed runtime.apply rules distinct) init := by
      check_call_policy) :
    RestrictedContract :=
  ⟨C, .ofInput C.installed runtime.apply rules distinct, init, proof⟩

end Omegyu
