import Omegyu.Lang.Stmt

/-!
# Typed statement continuations

The language of field operations and the DSL share the same
continuations for reading and writing a place of storage.
-/

namespace Omegyu

/-- A statement under construction: given what to do with its result, the
whole statement. `ι` is the value the contract's constructor installs. -/
def Code (V : Ty → Type) (ι : Operand) (α : Type) : Type :=
  (ρ : Ty) → (α → Stmt V ι ρ) → Stmt V ι ρ

/-- A helper producing a typed DSL object, such as an interface handle.
Use `Action` for functions that return ABI values. -/
abbrev CodeOf (F : (Ty → Type) → Type) :=
  {ι : Operand} → {V : Ty → Type} → Code V ι (F V)

namespace Code

instance : Monad (Code V ι) where
  pure a := fun _ k => k a
  bind m f := fun ρ k => m ρ fun a => f a ρ k

/-- Runs a statement and names its value. -/
def stmt (s : Stmt V ι τ) : Code V ι (Expr V τ) :=
  fun _ k => .bind s fun x => k (.var x)

/-- Runs a statement that computes nothing. -/
def exec (s : Stmt V ι .unit) : Code V ι Unit :=
  fun _ k => .bind s fun _ => k ()

/-- Runs a statement for what it does, whatever it computes. -/
def discard (s : Stmt V ι τ) : Code V ι Unit :=
  fun _ k => .bind s fun _ => k ()

/-- The statement that computes the result. -/
def toStmt (m : Code V ι (Expr V τ)) : Stmt V ι τ := m τ .ret

/-- The statement of code that computes nothing. -/
def toUnit (m : Code V ι Unit) : Stmt V ι .unit := m .unit fun _ => .ret (.const ())

theorem pure_apply (a : α) (ρ : Ty) (k : α → Stmt V ι ρ) :
    (pure a : Code V ι α) ρ k = k a := rfl

theorem bind_apply (m : Code V ι α) (f : α → Code V ι β) (ρ : Ty)
    (k : β → Stmt V ι ρ) : (m >>= f) ρ k = m ρ fun a => f a ρ k := rfl

end Code

variable {V : Ty → Type} {ι : Operand}

/-- Computes an expression once and names its value. -/
def val (e : Expr V τ) : Code V ι (Expr V τ) := .stmt (.ret e)

/-- Reads a place of storage. -/
def Ref.load (r : Ref V (.value τ)) : Code V ι (Expr V τ) := .stmt (.load r)

/-- Writes a place of storage. -/
def Ref.set (r : Ref V (.value τ)) (e : Expr V τ) : Code V ι Unit := .exec (.store r e)

end Omegyu
