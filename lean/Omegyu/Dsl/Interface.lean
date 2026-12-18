import Omegyu.Dsl.Notation
import Omegyu.Lang.Derive

/-!
# Methods from signatures

What `deriving Interface` (`Omegyu/Dsl/Deriving/Interface.lean`) builds on.
`sig.implement h` is the method a signature names, implemented by `h`,
whose type the signature gives: a Lean function of an expression for each
parameter to code of the result, or to code of nothing when the signature
has no result.  `Interface.Handlers I` is one handler for each signature of
`I`, each tagged by its signature, in order; `handlers.module` is the part
of a contract with exactly those methods, given the proof that the views
only read, and claims `I`.  A derived interface's `Impl` is turned into one.

The functions from methods to methods here put code before a method's body
that sees its arguments (`Method.guard`), or add a parameter that such code
consumes (`Method.withParam`).  A view stays a view only with the proof that
the added code is read-only (`Code.Quiet`), which `quiet_proof` finds.
-/

namespace Omegyu

variable {V : Ty → Type}

namespace Sig

/-- The code of a method with the signature: a Lean function of an
expression for each parameter, for every type of variables. -/
abbrev Handler (sig : Sig) : Type 1 :=
  Action sig.params sig.result

/-- The body of a method with the signature. -/
def body (sig : Sig) (h : sig.Handler) : {V : Ty → Type} → Fn V sig.params sig.result :=
  Out.fn sig.result h

/-- The method a signature names, implemented by a handler.  A view's
handler must be read-only, which `view_proof` finds. -/
def implement (sig : Sig) (h : sig.Handler)
    (reads : sig.mutability = .view → Fn.All Stmt.ReadOnly (sig.body h (V := Ty.denote)) := by
      view_proof) : Method where
  name := sig.name
  params := sig.params
  result := sig.result
  mutability := sig.mutability
  body := sig.body h
  reads := reads
  names := sig.names

end Sig

/-! ## Implementations of interfaces -/

/-- A handler for each signature of an interface, tagged by it, in order. -/
inductive Interface.Handlers : Interface → Type 1
  | nil : Handlers []
  | cons (sig : Sig) (handler : sig.Handler) {sigs : Interface} (rest : Handlers sigs) :
      Handlers (sig :: sigs)

namespace Interface.Handlers

/-- The views among the handlers are read-only. -/
def Reads : {I : Interface} → I.Handlers → Prop
  | _, .nil => True
  | _, .cons sig h rest =>
    (sig.mutability = .view → Fn.All Stmt.ReadOnly (sig.body h (V := Ty.denote))) ∧ Reads rest

/-- The methods of the handlers: one for each signature, in order. -/
def methods : {I : Interface} → (hs : I.Handlers) → hs.Reads → List Method
  | _, .nil, _ => []
  | _, .cons sig h rest, reads => sig.implement h (And.left reads) :: methods rest (And.right reads)

/-- The part of a contract the handlers are, built to implement `I`, given
that its views only read. -/
def module {I : Interface} (hs : I.Handlers) (reads : hs.Reads) : Module :=
  { methods := hs.methods reads, interfaces := [I] }

end Interface.Handlers

/-! ## Code added to methods -/

/-- Code that writes nothing: whatever read-only code follows it, the whole
is read-only. -/
def Code.Quiet (g : Code Ty.denote Unit) : Prop :=
  ∀ (ρ : Ty) (k : Unit → Stmt Ty.denote ρ), (∀ u, (k u).ReadOnly) → (g ρ k).ReadOnly

/-- Proves that a method is not a view, or that code added to a view is
read-only, by following its statements. -/
macro "quiet_proof" : tactic =>
  `(tactic| first
    | (intro h; cases h; done)
    | (intros; refine fun _ _ follows => ?_
       repeat' (first | exact follows _ | constructor | intro _)))

namespace Method

/-- The method preceded by a check of its arguments.  A view stays one, so
the check must be read-only. -/
def guard (m : Method) (check : {V : Ty → Type} → Args V m.params → Code V Unit)
    (quiet : m.mutability = .view → ∀ xs, (check (V := Ty.denote) xs).Quiet := by quiet_proof) :
    Method :=
  m.rewrite (fun xs st => check xs _ fun _ => st)
    fun view xs _ holds => quiet view xs _ _ fun _ => holds

/-- The method with one more parameter of type `τ` after its own, which
code that sees all the arguments consumes before the body runs.  A view
stays one, so that code must be read-only. -/
def withParam (m : Method) (τ : Ty)
    (consume : {V : Ty → Type} → Args V m.params → Expr V τ → Code V Unit)
    (quiet : m.mutability = .view → ∀ xs x, (consume (V := Ty.denote) xs x).Quiet := by
      quiet_proof) :
    Method :=
  m.extend τ (fun xs x st => consume xs x _ fun _ => st)
    fun view xs x _ holds => quiet view xs x _ _ fun _ => holds

end Method

namespace Module

/-- Every method of the module preceded by a check of its arguments, which
may depend on the method.  Each keeps its signature, so the module
implements the interfaces it was built for. -/
def guard (check : (m : Method) → {V : Ty → Type} → Args V m.params → Code V Unit)
    (quiet : ∀ m, m.mutability = .view → ∀ xs, (check m (V := Ty.denote) xs).Quiet)
    (M : Module) : Module :=
  { M.mapMethods fun m => m.guard (check m) (quiet m) with interfaces := M.interfaces }

/-- Every method of the module with one more parameter of type `τ` after its
own, which code that sees all the arguments consumes before the body
runs. -/
def withParam (τ : Ty)
    (consume : (m : Method) → {V : Ty → Type} → Args V m.params → Expr V τ → Code V Unit)
    (quiet : ∀ m, m.mutability = .view → ∀ xs x, (consume m (V := Ty.denote) xs x).Quiet)
    (M : Module) : Module :=
  M.mapMethods fun m => m.withParam τ (consume m) (quiet m)

end Module
end Omegyu
