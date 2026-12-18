import Omegyu.Std.Storage.Packing.Generic.Consecutive

/-!
# One declaration for record layout and its capacity law

A declaration lists the source fields in order. Adding a field extends
the projection type by that field's typed handle and reader. An automatic
declaration takes no position data. The general form admits explicit
positions anywhere in the same sequence.
-/

namespace Omegyu.Std.Packing.Generic

inductive Declaration {A : Type} (position : A → Anchor) : (Shape → Type 1) → Type 2 where
  | empty : Declaration position (fun _ => PUnit)
  | field {P} (before : Declaration position P) (α : Type) {s S} [Storable α s S]
      (name : String) (at_ : A) : Declaration position (More P α)

namespace Declaration

variable {A : Type} {position : A → Anchor} {P : Shape → Type 1} {n : Nat}

/-- Interpret the fields in source order, retaining the type of the
projections at every step. -/
def fold {F : (Shape → Type 1) → Type u} (initial : F (fun _ => PUnit))
    (step : ∀ {Q}, F Q → (α : Type) → {s : Shape} → {S : (Ty → Type) → Type} →
      [Storable α s S] → String → A → F (More Q α)) :
    {P : Shape → Type 1} → Declaration position P → F P
  | _, .empty => initial
  | _, @Declaration.field _ _ _ before α _ _ _ name at_ =>
    step (before.fold initial step) α name at_

/-- Field types and annotations determine the space requirements.
Projection names never enter the capacity predicate. -/
def demand (d : Declaration position P) : Plan.Demand :=
  d.fold (F := fun _ => Plan.Demand) .empty fun {_} spec α {_ _} [_] _ at_ =>
    spec.add α (position at_)

/-- A unit annotation makes explicit placement impossible. -/
def automatic (_ : Unit) : Anchor := .auto

def consecutive (d : Declaration automatic P) : Builder P :=
  d.fold (F := Builder) start fun {_} b α {_ _} [_] name _ => Builder.traversal.add b α name

theorem consecutive_realizes (d : Declaration automatic P) :
    d.consecutive.Realizes d.demand := by
  induction d with
  | empty => exact Builder.Realizes.start
  | field _ α name _ ih => exact ih.add α name

theorem consecutive_le (d : Declaration automatic P) (room : d.demand.Fits n) :
    d.consecutive.finish.shape.span ≤ n :=
  d.consecutive_realizes.finish_le room

def plan (d : Declaration id P) : Option (Plan P) :=
  d.fold (F := fun Q => Option (Plan Q)) (some .empty) fun {_} candidate α {_ _} [_] name at_ =>
    candidate.bind fun b => b.add α name at_

theorem plan_matches (d : Declaration id P) : Plan.Matches d.plan d.demand := by
  induction d with
  | empty => exact Plan.Matches.empty
  | field _ α name at_ ih => exact ih.add α name at_

/-- An open annotation is accepted only if the assembled record has
the requested positions. -/
def checked (d : Declaration id P) (ok : Record P → Prop) [DecidablePred ok] :
    Option {r : Record P // ok r} :=
  verify (d.plan.bind Plan.finish) ok

theorem checked_le (d : Declaration id P) {ok : Record P → Prop} [DecidablePred ok]
    (valid : (d.checked ok).isSome = true) (room : d.demand.Fits n) :
    ((d.checked ok).get valid).val.shape.span ≤ n :=
  d.plan_matches.get_le valid room

/-- Concrete declarations can emit specialized projection terms.
Check their actual shape against the same declaration. -/
theorem concrete_le (d : Declaration id P) (shape : Shape)
    (checked : Plan.Within shape d.plan) (room : d.demand.Fits n) :
    shape.span ≤ n :=
  d.plan_matches.span_le checked room

end Declaration

end Omegyu.Std.Packing.Generic
