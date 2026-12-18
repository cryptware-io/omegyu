import Omegyu.Std.Storage.Packing.Scalar

/-!
# Typed fields and projections

A product and a choice both have a format for each member. Projecting
from the original expression avoids reconstructing each remaining tuple.
The ordered side types retain the types of dynamic components.
-/

namespace Omegyu.Std.Packing

variable {V : Ty → Type} {τ : Ty} {ts : List Ty} {ns : List String} {c : Context}

namespace Check

def predicate {P : τ.denote → Prop} (check : Check τ P) (x : Expr V τ) : Expr V .bool :=
  match check with
  | .all _ => .const true
  | .test f _ => f x

theorem predicate_eval {P : τ.denote → Prop} (check : Check τ P)
    {e : Expr Ty.denote τ} {x : τ.denote} (h : e.eval c = .ok x) :
    ∃ b, (check.predicate e).eval c = .ok b ∧ (b = true ↔ P x) := by
  cases check with
  | all total => exact ⟨true, rfl, iff_of_true rfl (total x)⟩
  | test _ correct => exact correct h

def unconditional {P : τ.denote → Prop} : Check τ P → Bool
  | .all _ => true
  | .test .. => false

theorem holds {P : τ.denote → Prop} {check : Check τ P} (h : check.unconditional = true) :
    ∀ x, P x := by
  cases check with
  | all total => exact total
  | test _ _ => cases h

end Check

abbrev View (V : Ty → Type) (ts : List Ty) := ∀ {t}, Omegyu.Member ts t → Expr V t

namespace View

def tail (v : View V (τ :: ts)) : View V ts := fun m => v (.there m)

def project (e : Expr V (.tuple ts ns)) : View V ts := fun m => .get m e

def Holds (c : Context) (v : View Ty.denote ts) (xs : Values ts) : Prop :=
  ∀ {t} (m : Omegyu.Member ts t), (v m).eval c = .ok (Values.get m xs)

theorem Holds.tail {v : View Ty.denote (τ :: ts)} {x : Values (τ :: ts)}
    (h : Holds c v x) : Holds c (View.tail v) x.2 := by
  intro t m
  exact h (.there m)

theorem project_eval {e : Expr Ty.denote (.tuple ts ns)} {x : Values ts}
    (h : e.eval c = .ok x) : Holds c (project e) x := by
  intro t m
  unfold project
  rw [Expr.eval, h]
  rfl

theorem bind_eval {t : Ty} {xs : List Ty} {e : Expr Ty.denote t}
    {rest : Expr Ty.denote (.tuple xs)} {x : t.denote} {y : Values xs}
    (h : e.eval c = .ok x) (hr : rest.eval c = .ok y) :
    (Expr.cons (ns := ns) e rest).eval c = .ok (x, y) := by
  rw [Expr.eval, h, hr]
  rfl

end View

/-- A plan indexed by the original types in declaration order. -/
inductive Fields : List Ty → Type 1 where
  | nil : Fields []
  | cons {t ts} (field : Format t) (rest : Fields ts) : Fields (t :: ts)

namespace Fields

def sides : {ts : List Ty} → Fields ts → List Ty
  | _, .nil => []
  | _, .cons f fs => f.side :: fs.sides

def save : {ts : List Ty} → (fs : Fields ts) → Values ts → Values fs.sides
  | _, .nil, _ => ()
  | _, .cons f fs, (x, xs) => (f.save x, fs.save xs)

def keep : {ts : List Ty} → (fs : Fields ts) → View V ts → Expr V (.tuple fs.sides)
  | _, .nil, _ => .const ()
  | _, .cons f fs, v => .cons (f.keep (v .here)) (fs.keep (View.tail v))

def Fits : {ts : List Ty} → Fields ts → Values ts → Prop
  | _, .nil, _ => True
  | _, .cons f fs, (x, xs) => f.Fits x ∧ fs.Fits xs

def unconditional : {ts : List Ty} → Fields ts → Bool
  | _, .nil => true
  | _, .cons f fs => f.check.unconditional && fs.unconditional

theorem total {fs : Fields ts} (h : fs.unconditional = true) (xs : Values ts) :
    fs.Fits xs := by
  induction fs with
  | nil => trivial
  | cons f rest ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨Check.holds a xs.1, ih b xs.2⟩

def test : {ts : List Ty} → Fields ts → View V ts → Expr V .bool
  | _, .nil, _ => .const true
  | _, .cons f fs, v =>
    if f.check.unconditional then fs.test (View.tail v)
    else if fs.unconditional then f.check.predicate (v .here)
    else .and (f.check.predicate (v .here)) (fs.test (View.tail v))

theorem test_eval (fs : Fields ts) {v : View Ty.denote ts} {xs : Values ts}
    (h : View.Holds c v xs) :
    ∃ b, (fs.test v).eval c = .ok b ∧ (b = true ↔ fs.Fits xs) := by
  induction fs with
  | nil => exact ⟨true, rfl, iff_of_true rfl trivial⟩
  | cons f rest ih =>
    obtain ⟨a, ha, eq⟩ := f.check.predicate_eval (h .here)
    obtain ⟨b, hb, restEq⟩ := ih h.tail
    rw [test]
    split
    · next total =>
      exact ⟨b, hb, restEq.trans ⟨fun ht => ⟨Check.holds total xs.1, ht⟩, And.right⟩⟩
    · split
      · next good =>
        exact ⟨a, ha, eq.trans ⟨fun hx => ⟨hx, rest.total good xs.2⟩, And.left⟩⟩
      · refine ⟨a && b, ?_, ?_⟩
        · rw [Expr.eval, ha, Except.ok_bind]
          cases a
          · rfl
          · exact hb
        · rw [Bool.and_eq_true, eq, restEq]
          rfl

theorem keep_eval (fs : Fields ts) {v : View Ty.denote ts} {xs : Values ts}
    (h : View.Holds c v xs) (fits : fs.Fits xs) :
    (fs.keep v).eval c = .ok (fs.save xs) := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    exact View.bind_eval (f.keep_eval fits.1 (h .here)) (ih h.tail fits.2)

end Fields
end Omegyu.Std.Packing
