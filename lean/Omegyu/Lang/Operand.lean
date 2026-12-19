import Omegyu.Lang.Expr
import Omegyu.Lang.Value

/-!
# Types as their author names them

An operand is a type of the language together with the two Lean types an
author names it by: the type of its expressions in code and the type of
its values in specifications. A record keeps its field notation wherever
the type travels: through a signature, a call or the value a constructor
installs. The expression name is an alias of the ordinary expression
type, so an operand determines nothing about code beyond its type.

Statements are indexed by the operand of the value that their contract's
constructor installs. Reading that value has its type by construction.
Code written against one constructor result cannot be installed behind
another. A constructor runs before any value exists and reads the empty
tuple.
-/

namespace Omegyu

/-- An alias has only the identity constructor. Unlike a cast, matching
this witness exposes the original statement to the proof simplifier. -/
inductive Expr.Alias {α : Sort u} (x : α) : α → Type where
  | same : Alias x x

/-- Keep the names used for field notation alongside the wire type. -/
structure Operand where
  ty : Ty
  /-- The type of its expressions in code, with a record's projections. -/
  expr : (Ty → Type) → Type
  valid : Expr.Alias (fun V => Expr V ty) expr
  /-- The Lean type of its values in specifications. -/
  host : Type
  value : Value host ty

instance : Coe Ty Operand := ⟨fun τ => ⟨τ, fun V => Expr V τ, .same, Val τ, .val τ⟩⟩

namespace Operand

/-- The operand of a type under no other name than its expressions and
its values. -/
abbrev of (τ : Ty) : Operand := ⟨τ, fun V => Expr V τ, .same, Val τ, .val τ⟩

/-- Nothing installed. A constructor's own code reads this, and so does a
contract whose constructor returns nothing. -/
abbrev unit : Operand := ⟨.unit, fun V => Expr V .unit, .same, Unit, .unit⟩

/-- The value some words hold, as a specification names it. -/
def read (o : Operand) (words : List U256) : o.host :=
  o.value.ofVal (o.ty.decode words)

/-- The words that hold a value. -/
def write (o : Operand) (value : o.host) : List U256 :=
  o.ty.encode (o.value.toVal value)

/-- A function of a value of the operand, in the Lean type its author
wrote. Where one is expected, `fun terms => terms.token` needs no type on
its binder: the type is the operand's own name. -/
abbrev Given (o : Operand) (β : Type) : Type :=
  match o with
  | ⟨_, _, _, host, _⟩ => host → β

/-- The function at a value. -/
def Given.apply {β : Type} : {o : Operand} → o.Given β → o.host → β
  | ⟨_, _, _, _, _⟩, f, x => f x

/-- The function that ignores the value. -/
def Given.const {β : Type} (b : β) : {o : Operand} → o.Given β
  | ⟨_, _, _, _, _⟩ => fun _ => b

end Operand
end Omegyu
