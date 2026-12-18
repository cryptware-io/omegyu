import Omegyu.Lang.Inventory
import Omegyu.Lang.Related

/-!
# Exclusive storage

A reservation is carried by the entry that introduces it. The final
contract checks every reservation against all installed code. Repeated
uses of a shared policy impose all their obligations. A single-owner
reservation conflicts with *any* other claim on the same name and region.

A protected statement can use other storage freely. To touch the reserved
root it must use an operation admitted by the owning component. Delegation
has no structural rule because it runs in the same account.
-/

namespace Omegyu

abbrev Permission := {τ : Ty} → Stmt Ty.denote τ → Prop

structure Reservation where
  root : FieldDecl
  entry : Permission
  single : Bool := true
  /-- A persistent capability may also admit a specific initializer.
  By default no constructor operation may touch the reserved root. -/
  initial : Permission := fun _ => False

def Reservation.Compatible (a b : Reservation) : Prop :=
  a.root.Distinct b.root ∨ (a.single = false ∧ b.single = false)

instance : DecidableRel Reservation.Compatible := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

namespace Stmt

inductive Protected (root : FieldDecl) (grant : Permission) :
    {τ : Ty} → Stmt Ty.denote τ → Prop where
  | ret {τ} (e : Expr Ty.denote τ) : Protected root grant (.ret e)
  | bind {σ τ} {x : Stmt Ty.denote σ} {k : σ.denote → Stmt Ty.denote τ} :
    Protected root grant x → (∀ v, Protected root grant (k v)) → Protected root grant (.bind x k)
  | ite {τ} {b : Expr Ty.denote .bool} {t e : Stmt Ty.denote τ} :
    Protected root grant t → Protected root grant e → Protected root grant (.ite b t e)
  | load {τ} (r : Ref Ty.denote (.value τ)) :
    decide (r.rootDecl.Distinct root) = true → Protected root grant (.load r)
  | store {τ} (r : Ref Ty.denote (.value τ)) (v : Expr Ty.denote τ) :
    decide (r.rootDecl.Distinct root) = true → Protected root grant (.store r v)
  | revert {τ} (e : ErrorDecl) (xs : Args Ty.denote e.params) :
    Protected root grant (.revert (τ := τ) e xs)
  | panic {τ} (code : Nat) : Protected root grant (.panic (τ := τ) code)
  | emit (e : EventDecl) (xs : Args Ty.denote e.params) : Protected root grant (.emit e xs)
  | loop {σ} {n : Expr Ty.denote .u256} {init : Expr Ty.denote σ}
      {body : U256 → σ.denote → Stmt Ty.denote σ} :
    (∀ i acc, Protected root grant (body i acc)) → Protected root grant (.loop n init body)
  | call {gas : CallGas} (target : Expr Ty.denote .address) (sig : Sig) (ether : Ether Ty.denote sig.mutability)
      (xs : Args Ty.denote sig.params) : Protected root grant (.call target sig ether xs gas)
  | staticCall {gas : CallGas} (xs : Args Ty.denote [.address, .bytes]) : Protected root grant (.staticCall xs gas)
  | rawCall {gas : CallGas} (xs : Args Ty.denote [.address, .u256, .bytes]) : Protected root grant (.rawCall xs gas)
  | transfer {gas : CallGas} {status : CallStatus} (target : Expr Ty.denote .address) (amount : Expr Ty.denote .u256) :
    Protected root grant (.transfer target amount gas status)
  | immutable (result : Ty) : Protected root grant (.immutable result)
  | calldata : Protected root grant .calldata
  | hasCode (account : Expr Ty.denote .address) : Protected root grant (.hasCode account)
  | balance (account : Expr Ty.denote .address) : Protected root grant (.balance account)
  | create (xs : Args Ty.denote [.bytes, .u256]) : Protected root grant (.create xs)
  | create2 (xs : Args Ty.denote [.bytes, .u256, .u256]) : Protected root grant (.create2 xs)
  | permit {τ} {st : Stmt Ty.denote τ} : grant st → Protected root grant st

abbrev Private (root : FieldDecl) : Permission := Protected root (fun _ => False)

end Stmt

/-- A conjunction over a concrete list. Repeated requirements can use
the same proof term. -/
def Every {α : Type _} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: as => P a ∧ Every P as

theorem Every.mem {α : Type _} {P : α → Prop} {xs : List α} (all : Every P xs) :
    ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact all.1
    · exact ih all.2 x h

/-- Adjacent applications of the very same policy require the same
entry proof. Uniqueness is checked separately on the unabridged list. -/
theorem Every.again {P : Reservation → Prop} {x : Reservation} {xs : List Reservation}
    (tail : Every P (x :: xs)) : Every P (x :: x :: xs) :=
  ⟨tail.1, tail⟩

open Lean Meta Elab Tactic in
private partial def proveAccess (g : MVarId) : MetaM Unit := g.withContext do
  let raw ← g.getType
  if raw.isAppOf ``Every && raw.getAppArgs[0]!.isConstOf ``Reservation then
    let saved ← saveState
    let next ← try g.applyConst ``Every.again catch _ => saved.restore; pure []
    if let [sub] := next then
      proveAccess sub
      return
  let type ← whnf raw
  if type.isForall then
    proveAccess (← g.intro1P).2
    return
  if type.isAppOf ``Eq then
    try discard <| g.applyConst ``Eq.refl; return
    catch _ => throwError "storage ownership check failed: {type}"
  if type.isAppOf ``Stmt.Protected then
    let st ← whnf type.getAppArgs.back!
    let some kind := st.getAppFn.constName?
      | throwError "supply explicit storage evidence for {st}"
    if kind == ``Stmt.bind then
      let saved ← saveState
      try
        for p in ← g.applyConst ``Stmt.Protected.permit do
          for sub in ← p.constructor do proveAccess sub
        return
      catch _ => saved.restore
    if kind == ``Stmt.delegateCall then
      throwError "delegation may modify reserved storage"
    -- A single reading determines every statement field. The grant case
    -- above still uses unification to recognize user-defined operations.
    let ctor := Name.str ``Stmt.Protected kind.getString!
    for p in ← Structural.apply g type ctor #[st] do proveAccess p
    return
  for p in ← g.constructor do proveAccess p

open Lean Elab Tactic in
/-- Follow every branch of the denoted program. A user can always supply
the evidence directly when unification cannot find an operation. -/
elab "respect_storage" : tactic => do
  liftMetaTactic fun goal => do
    proveAccess goal
    return []

end Omegyu
