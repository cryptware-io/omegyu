import Omegyu.Std.Storage.Packing.Generic.Projection
import Omegyu.Std.Storage.Packing.Focus.Law

/-!
# Access through a derived record

A law about a storage operation relates its handle to a host observation
and describes what each write preserves. Transport the law through a
physical path and through the public field projections of a storage plan.
The enclosing reference must resolve. No storage region is fixed.
-/

namespace Omegyu.Std.Packing.Generic

variable {α β : Type} {S T : (Ty → Type) → Type} {σ τ : Shape}

theorem Location.within (path : Location σ τ) (p : Place σ) :
    (path.place p).Within p := by
  obtain ⟨base, read, ref, place, route⟩ := path
  dsimp only
  induction route with
  | root => exact .refl _
  | left _ ih => exact (Place.within_fst _).trans ih
  | right _ ih => exact (Place.within_snd _).trans ih

/-- A field operation satisfies its law at every resolved reference.
The caller can use any consequence of the guaranteed frame. -/
def Implements (read : σ.denote → α) (store : Ref Ty.denote σ → S Ty.denote)
    (law : Binding.Law α S) (keep : Place σ → State → State → Prop) : Prop :=
  ∀ ⦃c : Context⦄ ⦃r : Ref Ty.denote σ⦄ ⦃p : Place σ⦄, r.eval c = .ok p →
    ∀ R : State → State → Prop, (∀ s u, keep p s u → R s u) →
      law c (store r) (fun s => read (s.view p)) R

namespace Implements

variable {law : Binding.Law α S} {b : Binding α S}

/-- A binding inherits the observation and frame of its lens. -/
theorem focus {block} (h : b.Satisfies law) (lens : Focus.Lens block b.ty) :
    Implements (σ := .value block) (b.decode ∘ lens.read)
      (fun r => b.bind (lens.bind r)) law
      (fun p s u => State.Kept p s u ∧ lens.frame (s.get p) (u.get p)) := by
  intro c r p resolved R weaken
  exact h (lens.valid r) resolved R fun s u rest kept => weaken s u ⟨kept, rest⟩

/-- A whole static block can be overwritten without reading it first. -/
theorem whole (h : b.Satisfies law) (fixed : b.ty.dynamic = false) :
    Implements (σ := .value b.ty) b.decode (fun r => b.bind (.direct r)) law State.Kept := by
  intro c r p resolved R weaken
  exact focus h (.whole fixed) resolved R fun s u post => weaken s u post.1

/-- A shared block preserves every other checked part as well as
the storage outside the block. -/
theorem shared (h : b.Satisfies law) {g : Group} (q : Part.Total g b.ty) :
    Implements (σ := .value g.block.ty) (fun w => b.decode (q.read w))
      (fun r => b.bind (.part q r)) law (fun p s u =>
        State.Kept p s u ∧ ∀ {t} (other : Part g t), q.index ≠ other.index →
          other.read (u.get p) = other.read (s.get p)) :=
  focus h (.shared q)

/-- The same field law holds inside any enclosing product, with the
original frame at the selected place. -/
theorem inside {read : τ.denote → α} {store : Ref Ty.denote τ → S Ty.denote}
    {keep : Place τ → State → State → Prop} (h : Implements read store law keep)
    (path : Location σ τ) :
    Implements (read ∘ path.read) (fun r => store (path.ref r)) law (keep ∘ path.place) := by
  intro c r p resolved R weaken
  simp only [Function.comp_apply, path.view]
  exact h (path.eval resolved) R weaken

end Implements

/-- Apply a column law to named fields of the installed decoder and
the public handles. A projection may select an entire subtree. -/
theorem Projection.Agrees.access [i : Storable α σ S] {p : Projection σ}
    {values : α → p.Values} {handles : ∀ {V}, S V → p.Handles V}
    (h : p.Agrees (StoragePlan.resolved (i := i)) S values handles)
    (value : p.Values → β) (handle : ∀ {V}, p.Handles V → T V)
    {law : Binding.Law β T} {keep : Place σ → State → State → Prop}
    (column : Implements (value ∘ p.read) (fun r => handle (p.store r)) law keep) :
    Implements (σ := σ) (fun w => value (values (Storable.ofShape w)))
      (fun r => handle (handles (Storable.store α r))) law keep := by
  intro c r loc resolved R weaken
  change law c (handle (handles (Storable.store α r))) (fun s => value (values (s.as α loc))) R
  simp only [h.store, h.read]
  exact column resolved R weaken

end Omegyu.Std.Packing.Generic
