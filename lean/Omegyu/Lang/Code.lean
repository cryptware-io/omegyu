import Omegyu.Lang.Stmt

/-!
# Typed statement continuations

The language of field operations and the DSL share the same
continuations for reading and writing a place of storage.
-/

namespace Omegyu

/-- A statement under construction: given what to do with its result, the
whole statement. -/
def Code (V : Ty → Type) (α : Type) : Type :=
  (ρ : Ty) → (α → Stmt V ρ) → Stmt V ρ

/-- A helper producing a typed DSL object, such as an interface handle.
Use `Action` for functions that return ABI values. -/
abbrev CodeOf (F : (Ty → Type) → Type) := {V : Ty → Type} → Code V (F V)

namespace Code

instance : Monad (Code V) where
  pure a := fun _ k => k a
  bind m f := fun ρ k => m ρ fun a => f a ρ k

/-- Runs a statement and names its value. -/
def stmt (s : Stmt V τ) : Code V (Expr V τ) :=
  fun _ k => .bind s fun x => k (.var x)

/-- Runs a statement that computes nothing. -/
def exec (s : Stmt V .unit) : Code V Unit :=
  fun _ k => .bind s fun _ => k ()

/-- Runs a statement for what it does, whatever it computes. -/
def discard (s : Stmt V τ) : Code V Unit :=
  fun _ k => .bind s fun _ => k ()

/-- The statement that computes the result. -/
def toStmt (m : Code V (Expr V τ)) : Stmt V τ := m τ .ret

/-- The statement of code that computes nothing. -/
def toUnit (m : Code V Unit) : Stmt V .unit := m .unit fun _ => .ret (.const ())

theorem pure_apply (a : α) (ρ : Ty) (k : α → Stmt V ρ) :
    (pure a : Code V α) ρ k = k a := rfl

theorem bind_apply (m : Code V α) (f : α → Code V β) (ρ : Ty)
    (k : β → Stmt V ρ) : (m >>= f) ρ k = m ρ fun a => f a ρ k := rfl

end Code

variable {V : Ty → Type}

/-- Computes an expression once and names its value. -/
def val (e : Expr V τ) : Code V (Expr V τ) := .stmt (.ret e)

/-- Reads a place of storage. -/
def Ref.load (r : Ref V (.value τ)) : Code V (Expr V τ) := .stmt (.load r)

/-- Writes a place of storage. -/
def Ref.set (r : Ref V (.value τ)) (e : Expr V τ) : Code V Unit := .exec (.store r e)

end Omegyu
