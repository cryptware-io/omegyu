import Lean.Elab.Tactic.Basic
import Lean.Meta.AbstractNestedProofs
import Lean.Meta.Tactic.Constructor
import Lean.Meta.Tactic.Intro
import Omegyu.Lang.Derived
import Omegyu.Lang.Stmt

/-!
# The same code at two types of variables

A method's body is a Lean function of a type of variables `V`: the meaning
reads it at `Ty.denote`, the compiler at its own variables and the
inventory at `Blank`.  Lean does not prove that a function written for
every `V` is the same code at each, since a definition may compare its
type argument with another by classical choice.  `Stmt.Related Γ s₁ s₂`
says it of two readings: the same constructors with the same constants,
types, roots and declarations, and a variable of one where the other has
its partner in `Γ`, the pairs bound so far (Chlipala's well-formedness of
parametric higher-order syntax).  A binder extends `Γ` with a fresh pair,
whatever the two variables are.

`Fn.Uniform` and the contract’s `UniformBodies` ask it of every two
readings.  `uniform_proof` proves it of code written in the language by
applying the constructors: what Lean computes before code exists, such as
a `do` block, a loop of Lean or a combinator, is unfolded first.
-/

namespace Omegyu

/-- A function of the language: a statement under its parameters. -/
def Fn (V : Ty → Type) (ι : Operand) : List Ty → Ty → Type
  | [], result => Stmt V ι result
  | p :: ps, result => V p → Fn V ι ps result

/-- Variables of two readings bound together, the latest first. -/
abbrev Pairs (V₁ V₂ : Ty → Type) := List ((τ : Ty) × V₁ τ × V₂ τ)

section

variable {V₁ V₂ : Ty → Type} {ι : Operand}

/-- Two readings of an expression. -/
inductive Expr.Related (Γ : Pairs V₁ V₂) : {τ : Ty} → Expr V₁ τ → Expr V₂ τ → Prop
  | var {τ : Ty} {x : V₁ τ} {y : V₂ τ} : ⟨τ, x, y⟩ ∈ Γ → Expr.Related Γ (.var x) (.var y)
  | const {τ : Ty} (v : τ.denote) : Expr.Related Γ (.const v) (.const v)
  | env {τ : Ty} (e : EnvVar τ) : Expr.Related Γ (.env e) (.env e)
  | envHash (op : EnvHash) {x₁ : Expr V₁ .u256} {x₂ : Expr V₂ .u256} :
    Expr.Related Γ x₁ x₂ → Expr.Related Γ (.envHash op x₁) (.envHash op x₂)
  | un {a b : Ty} (op : UnOp a b) {x₁ : Expr V₁ a} {x₂ : Expr V₂ a} : Expr.Related Γ x₁ x₂ →
    Expr.Related Γ (.un op x₁) (.un op x₂)
  | bin {a b c : Ty} (op : BinOp a b c) {x₁ : Expr V₁ a} {x₂ : Expr V₂ a} {y₁ : Expr V₁ b}
    {y₂ : Expr V₂ b} : Expr.Related Γ x₁ x₂ →
    Expr.Related Γ y₁ y₂ → Expr.Related Γ (.bin op x₁ y₁) (.bin op x₂ y₂)
  | cons {a : Ty} {as : List Ty} {ns : List String} {x₁ : Expr V₁ a} {x₂ : Expr V₂ a}
    {y₁ : Expr V₁ (.tuple as)} {y₂ : Expr V₂ (.tuple as)} :
    Expr.Related Γ x₁ x₂ → Expr.Related Γ y₁ y₂ →
      Expr.Related Γ (.cons (ns := ns) x₁ y₁) (.cons (ns := ns) x₂ y₂)
  | get {τs : List Ty} {ns : List String} {τ : Ty} (m : Member τs τ)
    {x₁ : Expr V₁ (.tuple τs ns)} {x₂ : Expr V₂ (.tuple τs ns)} :
    Expr.Related Γ x₁ x₂ → Expr.Related Γ (.get m x₁) (.get m x₂)
  | set {τs : List Ty} {ns : List String} {τ : Ty} (m : Member τs τ)
    {x₁ : Expr V₁ (.tuple τs ns)} {x₂ : Expr V₂ (.tuple τs ns)} {y₁ : Expr V₁ τ}
    {y₂ : Expr V₂ τ} :
    Expr.Related Γ x₁ x₂ → Expr.Related Γ y₁ y₂ → Expr.Related Γ (.set m x₁ y₁) (.set m x₂ y₂)
  | update {a : Ty} {n : Nat} {p : 0 < n} {v₁ : Expr V₁ (.vector a n p)}
    {v₂ : Expr V₂ (.vector a n p)} {i₁ : Expr V₁ .u256} {i₂ : Expr V₂ .u256} {x₁ : Expr V₁ a}
    {x₂ : Expr V₂ a} :
    Expr.Related Γ v₁ v₂ → Expr.Related Γ i₁ i₂ → Expr.Related Γ x₁ x₂ →
      Expr.Related Γ (.update v₁ i₁ x₁) (.update v₂ i₂ x₂)
  | and {x₁ y₁ : Expr V₁ .bool} {x₂ y₂ : Expr V₂ .bool} : Expr.Related Γ x₁ x₂ →
    Expr.Related Γ y₁ y₂ → Expr.Related Γ (.and x₁ y₁) (.and x₂ y₂)
  | or {x₁ y₁ : Expr V₁ .bool} {x₂ y₂ : Expr V₂ .bool} : Expr.Related Γ x₁ x₂ →
    Expr.Related Γ y₁ y₂ → Expr.Related Γ (.or x₁ y₁) (.or x₂ y₂)
  | ite {τ : Ty} {c₁ : Expr V₁ .bool} {c₂ : Expr V₂ .bool} {t₁ e₁ : Expr V₁ τ}
    {t₂ e₂ : Expr V₂ τ} : Expr.Related Γ c₁ c₂ →
    Expr.Related Γ t₁ t₂ → Expr.Related Γ e₁ e₂ → Expr.Related Γ (.ite c₁ t₁ e₁) (.ite c₂ t₂ e₂)

/-- Two readings of the arguments of an operation. -/
def Args.Related (Γ : Pairs V₁ V₂) : {τs : List Ty} → Args V₁ τs → Args V₂ τs → Prop
  | [], _, _ => True
  | _ :: _, (x₁, xs₁), (x₂, xs₂) => Expr.Related Γ x₁ x₂ ∧ Args.Related Γ xs₁ xs₂

/-- Two readings of a way into storage. -/
inductive Path.Related (Γ : Pairs V₁ V₂) {top : Shape} :
    {shape : Shape} → Path V₁ top shape → Path V₂ top shape → Prop
  | here : Path.Related Γ .here .here
  | key {κ : Ty} {rest : Shape} {p₁ : Path V₁ top (.map κ rest)} {p₂ : Path V₂ top (.map κ rest)}
    {k₁ : Expr V₁ κ} {k₂ : Expr V₂ κ} : Path.Related Γ p₁ p₂ →
    Expr.Related Γ k₁ k₂ → Path.Related Γ (.key p₁ k₁) (.key p₂ k₂)
  | fst {a b : Shape} {p₁ : Path V₁ top (.prod a b)} {p₂ : Path V₂ top (.prod a b)} :
    Path.Related Γ p₁ p₂ → Path.Related Γ (.fst p₁) (.fst p₂)
  | snd {a b : Shape} {p₁ : Path V₁ top (.prod a b)} {p₂ : Path V₂ top (.prod a b)} :
    Path.Related Γ p₁ p₂ → Path.Related Γ (.snd p₁) (.snd p₂)
  | count {e : Shape} {p₁ : Path V₁ top (.list e)} {p₂ : Path V₂ top (.list e)} :
    Path.Related Γ p₁ p₂ → Path.Related Γ (.count p₁) (.count p₂)
  | item {e : Shape} {p₁ : Path V₁ top (.list e)} {p₂ : Path V₂ top (.list e)}
    {i₁ : Expr V₁ .u256} {i₂ : Expr V₂ .u256} : Path.Related Γ p₁ p₂ →
    Expr.Related Γ i₁ i₂ → Path.Related Γ (.item p₁ i₁) (.item p₂ i₂)
  | tag {alts : List Shape} {p₁ : Path V₁ top (.sum alts)} {p₂ : Path V₂ top (.sum alts)} :
    Path.Related Γ p₁ p₂ → Path.Related Γ (.tag p₁) (.tag p₂)
  | alt {alts : List Shape} {a : Shape} {p₁ : Path V₁ top (.sum alts)}
    {p₂ : Path V₂ top (.sum alts)} (m : Shape.Alt alts a) :
    Path.Related Γ p₁ p₂ → Path.Related Γ (.alt p₁ m) (.alt p₂ m)

/-- Two readings of a place: the same root, region and shape, and ways
that are two readings of one. -/
inductive Ref.Related (Γ : Pairs V₁ V₂) {shape : Shape} : Ref V₁ shape → Ref V₂ shape → Prop
  | mk (region : Region) (name : String) (top : Shape) {info : StorageInfo top}
      {p₁ : Path V₁ top shape} {p₂} :
    Path.Related Γ p₁ p₂ →
    Ref.Related Γ ⟨region, name, top, p₁, info⟩ ⟨region, name, top, p₂, info⟩

/-- Two readings of the ether a call carries. -/
inductive Ether.Related (Γ : Pairs V₁ V₂) {m : Mutability} : Ether V₁ m → Ether V₂ m → Prop
  | none : Ether.Related Γ .none .none
  | some {a₁ : Expr V₁ .u256} {a₂ : Expr V₂ .u256} (payable : m = .payable) :
    Expr.Related Γ a₁ a₂ → Ether.Related Γ (.some a₁ payable) (.some a₂ payable)

/-- Two readings of a statement. -/
inductive Stmt.Related : Pairs V₁ V₂ → {τ : Ty} → Stmt V₁ ι τ → Stmt V₂ ι τ → Prop
  | ret {Γ : Pairs V₁ V₂} {τ : Ty} {e₁ : Expr V₁ τ} {e₂ : Expr V₂ τ} : Expr.Related Γ e₁ e₂ →
    Stmt.Related Γ (.ret e₁) (.ret e₂)
  | bind {Γ : Pairs V₁ V₂} {σ τ : Ty} {s₁ : Stmt V₁ ι σ} {s₂ : Stmt V₂ ι σ}
    {k₁ : V₁ σ → Stmt V₁ ι τ} {k₂ : V₂ σ → Stmt V₂ ι τ} :
    Stmt.Related Γ s₁ s₂ → (∀ x y, Stmt.Related (⟨σ, x, y⟩ :: Γ) (k₁ x) (k₂ y)) →
      Stmt.Related Γ (.bind s₁ k₁) (.bind s₂ k₂)
  | ite {Γ : Pairs V₁ V₂} {τ : Ty} {c₁ : Expr V₁ .bool} {c₂ : Expr V₂ .bool}
    {t₁ e₁ : Stmt V₁ ι τ} {t₂ e₂ : Stmt V₂ ι τ} : Expr.Related Γ c₁ c₂ →
    Stmt.Related Γ t₁ t₂ → Stmt.Related Γ e₁ e₂ → Stmt.Related Γ (.ite c₁ t₁ e₁) (.ite c₂ t₂ e₂)
  | load {Γ : Pairs V₁ V₂} {τ : Ty} {r₁ : Ref V₁ (.value τ)} {r₂ : Ref V₂ (.value τ)} :
    Ref.Related Γ r₁ r₂ → Stmt.Related Γ (.load r₁) (.load r₂)
  | store {Γ : Pairs V₁ V₂} {τ : Ty} {r₁ : Ref V₁ (.value τ)} {r₂ : Ref V₂ (.value τ)}
    {v₁ : Expr V₁ τ} {v₂ : Expr V₂ τ} : Ref.Related Γ r₁ r₂ →
    Expr.Related Γ v₁ v₂ → Stmt.Related Γ (.store r₁ v₁) (.store r₂ v₂)
  | revert {Γ : Pairs V₁ V₂} {τ : Ty} (e : ErrorDecl) {xs₁ : Args V₁ e.params}
    {xs₂ : Args V₂ e.params} : Args.Related Γ xs₁ xs₂ →
    Stmt.Related Γ (.revert (τ := τ) e xs₁) (.revert e xs₂)
  | panic {Γ : Pairs V₁ V₂} {τ : Ty} (code : Nat) :
    Stmt.Related Γ (.panic (τ := τ) code) (.panic code)
  | emit {Γ : Pairs V₁ V₂} (e : EventDecl) {xs₁ : Args V₁ e.params} {xs₂ : Args V₂ e.params} :
    Args.Related Γ xs₁ xs₂ → Stmt.Related Γ (.emit e xs₁) (.emit e xs₂)
  | loop {Γ : Pairs V₁ V₂} {σ : Ty} {n₁ : Expr V₁ .u256} {n₂ : Expr V₂ .u256}
    {init₁ : Expr V₁ σ} {init₂ : Expr V₂ σ} {body₁ : V₁ .u256 → V₁ σ → Stmt V₁ ι σ}
    {body₂ : V₂ .u256 → V₂ σ → Stmt V₂ ι σ} : Expr.Related Γ n₁ n₂ → Expr.Related Γ init₁ init₂ →
    (∀ i₁ i₂ a₁ a₂,
      Stmt.Related (⟨σ, a₁, a₂⟩ :: ⟨.u256, i₁, i₂⟩ :: Γ) (body₁ i₁ a₁) (body₂ i₂ a₂)) →
      Stmt.Related Γ (.loop n₁ init₁ body₁) (.loop n₂ init₂ body₂)
  | call {gas : CallGas} {Γ : Pairs V₁ V₂} {t₁ : Expr V₁ .address} {t₂ : Expr V₂ .address} (sig : Sig)
    {ether₁ : Ether V₁ sig.mutability} {ether₂ : Ether V₂ sig.mutability}
    {xs₁ : Args V₁ sig.params} {xs₂ : Args V₂ sig.params} : Expr.Related Γ t₁ t₂ →
    Ether.Related Γ ether₁ ether₂ → Args.Related Γ xs₁ xs₂ →
      Stmt.Related Γ (.call t₁ sig ether₁ xs₁ gas) (.call t₂ sig ether₂ xs₂ gas)
  | rawCall {gas : CallGas} {Γ : Pairs V₁ V₂} {xs₁ : Args V₁ [.address, .u256, .bytes]}
    {xs₂ : Args V₂ [.address, .u256, .bytes]} :
    Args.Related Γ xs₁ xs₂ → Stmt.Related Γ (.rawCall xs₁ gas) (.rawCall xs₂ gas)
  | staticCall {gas : CallGas} {Γ : Pairs V₁ V₂} {xs₁ : Args V₁ [.address, .bytes]}
      {xs₂ : Args V₂ [.address, .bytes]} :
    Args.Related Γ xs₁ xs₂ → Stmt.Related Γ (.staticCall xs₁ gas) (.staticCall xs₂ gas)
  | delegateCall {gas : CallGas} {Γ : Pairs V₁ V₂} {xs₁ : Args V₁ [.address, .bytes]}
    {xs₂ : Args V₂ [.address, .bytes]} :
    Args.Related Γ xs₁ xs₂ → Stmt.Related Γ (.delegateCall xs₁ gas) (.delegateCall xs₂ gas)
  | create {Γ : Pairs V₁ V₂} {xs₁ : Args V₁ [.bytes, .u256]} {xs₂ : Args V₂ [.bytes, .u256]} :
    Args.Related Γ xs₁ xs₂ → Stmt.Related Γ (.create xs₁) (.create xs₂)
  | create2 {Γ : Pairs V₁ V₂} {xs₁ : Args V₁ [.bytes, .u256, .u256]}
    {xs₂ : Args V₂ [.bytes, .u256, .u256]} :
    Args.Related Γ xs₁ xs₂ → Stmt.Related Γ (.create2 xs₁) (.create2 xs₂)
  | transfer {gas : CallGas} {status : CallStatus} {Γ : Pairs V₁ V₂} {t₁ : Expr V₁ .address} {t₂ : Expr V₂ .address}
    {a₁ : Expr V₁ .u256} {a₂ : Expr V₂ .u256} : Expr.Related Γ t₁ t₂ → Expr.Related Γ a₁ a₂ →
    Stmt.Related Γ (.transfer t₁ a₁ gas status) (.transfer t₂ a₂ gas status)
  | immutable {Γ : Pairs V₁ V₂} : Stmt.Related Γ .immutable .immutable
  | calldata {Γ : Pairs V₁ V₂} : Stmt.Related Γ .calldata .calldata
  | hasCode {Γ : Pairs V₁ V₂} {a₁ : Expr V₁ .address} {a₂ : Expr V₂ .address} :
    Expr.Related Γ a₁ a₂ → Stmt.Related Γ (.hasCode a₁) (.hasCode a₂)
  | balance {Γ : Pairs V₁ V₂} {a₁ : Expr V₁ .address} {a₂ : Expr V₂ .address} :
    Expr.Related Γ a₁ a₂ → Stmt.Related Γ (.balance a₁) (.balance a₂)

/-- Two readings of a function: of its statement under every pair of
arguments. -/
def Fn.Related {result : Ty} (Γ : Pairs V₁ V₂) :
    {params : List Ty} → Fn V₁ ι params result → Fn V₂ ι params result → Prop
  | [], f₁, f₂ => Stmt.Related Γ f₁ f₂
  | p :: _, f₁, f₂ => ∀ x y, Fn.Related (⟨p, x, y⟩ :: Γ) (f₁ x) (f₂ y)

end

/-- A function written for every type of variables is the same code at
every two of them. -/
def Fn.Uniform {ι : Operand} {params : List Ty} {result : Ty}
    (f : {V : Ty → Type} → Fn V ι params result) : Prop :=
  ∀ (V₁ V₂ : Ty → Type), Fn.Related [] (f (V := V₁)) (f (V := V₂))

open Lean Meta in
/-- Recover the shared indices from the goal and the constructor fields
from the final, already reduced operands. Letting unification rediscover these arguments
can unfold a complete layout at each step along a reference. Check the
assignments and the resulting proof against the original goal. -/
def Structural.apply (goal : MVarId) (target : Lean.Expr) (ctor : Name)
    (operands : Array Lean.Expr) :
    MetaM (List MVarId) := do
  let .ctorInfo info ← getConstInfo ctor | throwError "expected a constructor"
  let args := target.getAppArgs
  let params := args.extract 0 info.numParams
  let partialProof := mkAppN (mkConst ctor) params
  let (xs, _, result) ← forallMetaTelescope (← inferType partialProof)
  let fill (field value : Lean.Expr) : MetaM Unit := do
    if let .mvar id := field then
      if xs.contains field then
        unless ← id.isAssigned do
          unless ← id.checkedAssign value do throwError "incompatible constructor field"
  for pattern in result.getAppArgs, value in args do
    fill pattern value
  for pattern in result.getAppArgs.extract (args.size - operands.size) args.size,
      value in operands do
    unless pattern.getAppFn == value.getAppFn && pattern.getAppNumArgs == value.getAppNumArgs do
      throwError "the handlers have different constructors"
    for field in pattern.getAppArgs, term in value.getAppArgs do
      fill field term
  let proof ← instantiateMVars (mkAppN partialProof xs)
  unless ← goal.checkedAssign proof do throwError "incompatible readings"
  let goals := xs.toList.map (·.mvarId!)
  goals.filterM fun g => return !(← g.isAssigned)

open Lean Meta in
/-- State the goal over named proofs. A contract written in place carries
the evidence of its earlier steps as proof terms, and that evidence
repeats the contract. Reduction walks the arguments of an applied
recursive function as a tree, so it would visit each such proof at every
occurrence. A definition names its nested proofs for the same reason. -/
def Structural.stated (goal : MVarId) : MetaM MVarId := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let target ← if target.hasMVar then pure target else abstractNestedProofs target
  return (← mkFreshExprSyntheticOpaqueMVar target (← goal.getTag)).mvarId!

open Lean Meta in
/-- Close the goal with the name of its completed evidence. A later step
of the same contract then holds that name in place of the derivation.
Where the kernel decides whether the derivation holds, `decides` has it
check here, so a speculative proof can still try another way.

The derivation reads the values of the `let`s around the contract, such as
a method bound before it is installed. The named statement therefore
holds those values in place of the variables. Stated over the variables
alone it would claim the evidence for every value. -/
def Structural.conclude (goal evidence : MVarId) (rejected : MessageData)
    (decides : Bool := false) : MetaM Unit :=
  goal.withContext do
    let proof ← instantiateMVars (mkMVar evidence)
    if proof.hasMVar then throwError rejected
    let name := mkAuxTheorem (← evidence.getType) proof (zetaDelta := true)
    let named ←
      if decides then
        try withOptions (Elab.async.set · false) name catch _ => throwError rejected
      else name
    goal.assign named

open Lean Meta in
/-- Derive evidence for the goal over named proofs, then name it. -/
def Structural.derive (goal : MVarId) (prove : MVarId → MetaM Unit) (rejected : MessageData)
    (decides : Bool := false) : MetaM Unit := do
  let evidence ← Structural.stated goal
  prove evidence
  Structural.conclude goal evidence rejected decides

-- Only the constructor determined by the two readings can apply.
open Lean Meta Elab Tactic in
private partial def proveUniform (goal : MVarId) : MetaM Unit := goal.withContext do
  let type ← whnf (← goal.getType)
  if type.isForall then
    proveUniform (← goal.intro1P).2
    return
  let subgoals ← match type.getAppFn.constName? with
    | some ``List.Mem =>
      try goal.applyConst ``List.Mem.head
      catch _ => goal.applyConst ``List.Mem.tail
    | some relation =>
      if relation == ``Stmt.Related || relation == ``Expr.Related ||
          relation == ``Path.Related || relation == ``Ref.Related || relation == ``Ether.Related then
        let left ← whnf type.getAppArgs[type.getAppNumArgs - 2]!
        let some kind := left.getAppFn.constName?
          | throwError "cannot derive uniformity here, supply the uniformity proof explicitly"
        if kind == ``sorryAx then
          throwError "this code uses a definition that has an error: correct that definition first"
        unless (← getEnv).isConstructor kind do
          throwError "Lean could not determine the handler's next operation. Fix its parameters \
            or supply the uniformity proof explicitly."
        let ctor := Name.str relation kind.getString!
        Structural.apply goal type ctor #[left, ← whnf type.getAppArgs.back!]
      else goal.constructor
    | none => goal.constructor
  for g in subgoals do
    proveUniform g

open Lean Elab Tactic in
/-- Derive uniformity by reducing the handlers and pairing their binders. -/
elab "uniform_proof" : tactic => Derived.guard <| Derived.byChoices do
  -- A shared argument can occur in both readings. Filling it once does
  -- not check the other occurrence. Naming the completed term checks it
  -- before the tactic can report success, including inside a speculative
  -- proof.
  liftMetaTactic fun g => do
    Structural.derive g proveUniform "handler readings do not agree" (decides := true)
    return []

end Omegyu
