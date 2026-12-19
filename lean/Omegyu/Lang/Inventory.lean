import Omegyu.Lang.Layout
import Omegyu.Lang.Stmt

/-!
# What code names

The events a piece of code emits, the errors it reverts with, the methods
of other contracts it calls and the storage roots it uses, read off its
statements.  They are computed from the code, so an inventory cannot say
more or less than the code does, and a statement about it, such as "the
vault calls only these two methods", is checked by evaluation.

The inventory reads code at variables that carry nothing. Contracts
carry evidence that their bodies have the same shape when interpreted
or compiled.
-/

namespace Omegyu

/-- Variables that carry nothing: code read for its shape. -/
abbrev Blank (_ : Ty) : Type := Unit

/-- The root a place is under, with its shape. -/
def Ref.rootDecl {V : Ty → Type} {τ : Ty} (r : Ref V (.value τ)) : FieldDecl :=
  ⟨r.name, r.region, r.top⟩

/-- A raw call can select any method and must appear in the inventory
even though it has no signature. -/
inductive CallSite where
  | method (sig : Sig)
  | raw
  | staticCall
  | delegate
  | create
  | create2
  deriving DecidableEq, Repr

namespace Stmt

variable {ι : Operand}

/-- What the statements of a piece of code name, in order: `leaf` says it
of a statement that contains no other. -/
def gather {α : Type} (leaf : {τ : Ty} → Stmt Blank ι τ → List α) :
    {τ : Ty} → Stmt Blank ι τ → List α
  | _, .bind s k => gather leaf s ++ gather leaf (k ())
  | _, .ite _ t e => gather leaf t ++ gather leaf e
  | _, .loop _ _ body => gather leaf (body () ())
  | _, s => leaf s

/-- The event a statement emits. -/
def emitted : {τ : Ty} → Stmt Blank ι τ → List EventDecl
  | _, .emit e _ => [e]
  | _, _ => []

/-- The error a statement reverts with. -/
def raised : {τ : Ty} → Stmt Blank ι τ → List ErrorDecl
  | _, .revert e _ => [e]
  | _, _ => []

/-- The external method or unrestricted call a statement can make. -/
def called : {τ : Ty} → Stmt Blank ι τ → List CallSite
  | _, .call _ sig _ _ _ => [.method sig]
  | _, .rawCall _ _ => [.raw]
  | _, .staticCall _ _ => [.staticCall]
  | _, .delegateCall _ _ => [.delegate]
  | _, .create _ => [.create]
  | _, .create2 _ => [.create2]
  | _, _ => []

/-- Calls which can send ether. Raw calls and creation default to zero.
Computed amounts are counted even when they may evaluate to zero.
Delegated code can spend the host's balance without an explicit payment. -/
def paid : {τ : Ty} → Stmt Blank ι τ → List Unit
  | _, .rawCall (_, .const amount, _, _) _ => if amount = 0 then [] else [()]
  | _, .create (_, .const amount, _) | _, .create2 (_, _, .const amount, _) =>
    if amount = 0 then [] else [()]
  | _, .transfer .. | _, .rawCall _ _ | _, .delegateCall _ _ | _, .create _ | _, .create2 _ => [()]
  | _, .call _ _ (.some _ _) _ _ => [()]
  | _, _ => []

/-- A read of the value the constructor installed. -/
def imageReads : {τ : Ty} → Stmt Blank ι τ → List Unit
  | _, .immutable => [()]
  | _, _ => []

/-- The root a statement reads or writes. -/
def touched : {τ : Ty} → Stmt Blank ι τ → List FieldDecl
  | _, .load r => [r.rootDecl]
  | _, .store r _ => [r.rootDecl]
  | _, _ => []

/-- Placement constraints travel with the actual references. Keeping all
requests until after gathering detects inconsistent choices across modules. -/
def pins : {τ : Ty} → Stmt Blank ι τ → List Placed
  | _, .load r | _, .store r _ =>
    match r.info with
    | .pinned n _ => [⟨r.rootDecl, n⟩]
    | _ => []
  | _, _ => []

end Stmt
end Omegyu
