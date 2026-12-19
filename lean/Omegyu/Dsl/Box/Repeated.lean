import Omegyu.Dsl.Box

/-!
# Repetition of labelled fields

A group of direct children has two endpoints. If an item carries
additional information, keep its label and assemble its children in
the enclosing node's arena. The label array supports the same relative
access and fold as an ordinary sibling interval.
-/

namespace Omegyu.Box

variable {V : Ty → Type} {ι : Operand} {X A : Type} {t : Ty}

def Layer.bounds (xs : List X) : Layer (Expr V Span) X :=
  (Layer.many xs).relabel fun b => .const (b.1, b.2, ())

def Layer.repeated (project : A → Layer (Expr V t) X) (xs : List A) :
    Layer (Expr V (.array t)) X :=
  (Layer.traverse project xs).relabel Expr.ofList

def Children.labels (xs : Expr V (.array t))
    (openItem : Expr V t → Code V ι X) : Children V ι X :=
  ⟨.const 0, .un .count xs, fun i => do openItem (← val (.bin .item xs i))⟩

/-- Check the whole array even if the consumer never opens an item. -/
def Children.validate (xs : Expr V (.array t)) (check : Expr V t → Code V ι Unit) :
    Code V ι Unit := do
  let _ ← forRange (.un .count xs) (Expr.const (τ := .unit) ()) fun i _ => do
    check (← val (.bin .item xs i))
    return .const ()
  return ()

end Omegyu.Box
