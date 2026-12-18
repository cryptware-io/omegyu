import Omegyu.Evm.Resource.Analysis

/-! # Several summaries in one traversal of the reachable states -/

namespace Omegyu.Evm.Gas.Analysis

variable {σ α β : Type} {fork : Fork} {oracle : Oracle fork}

def Algebra.pair (l : Algebra σ α) (r : Algebra σ β) : Algebra σ (α × β) where
  empty := (l.empty, r.empty)
  join a b := (l.join a.1 b.1, r.join a.2 b.2)
  prepend s t a b := (l.prepend s t a b.1, r.prepend s t a b.2)

private theorem collect_map (alg : Algebra σ α) (other : Algebra σ β)
    (f : α → β) (empty : f alg.empty = other.empty)
    (join : ∀ a b, f (alg.join a b) = other.join (f a) (f b))
    {solve : σ → Option α} {project : σ → Option β}
    (same : ∀ s, (solve s).map f = project s) (xs : List σ) :
    (alg.collect solve xs).map f = other.collect project xs := by
  induction xs with
  | nil => exact congrArg some empty
  | cons x xs ih =>
    rw [Algebra.collect, Algebra.collect, ← same, ← ih]
    cases solve x <;> cases alg.collect solve xs <;> simp [join]

/-- An operation preserving the three constructors commutes with
analysis, including an inconclusive answer at any state or depth. -/
theorem fold_map (model : Analysis σ oracle)
    (alg : Algebra σ α) (other : Algebra σ β) (f : α → β)
    (empty : f alg.empty = other.empty)
    (join : ∀ a b, f (alg.join a b) = other.join (f a) (f b))
    (prepend : ∀ s t a b, f (alg.prepend s t a b) = other.prepend s t a (f b))
    (fuel : Nat) (s : σ) :
    (model.fold alg fuel s).map f = model.fold other fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [fold, fold]
    cases model.inspect s with
    | none => rfl
    | some p =>
      obtain ⟨a, next⟩ := p
      simp only [bind, Option.bind]
      rw [← collect_map alg other f empty join ih next]
      cases alg.collect (model.fold alg n) next <;> simp [prepend]

theorem fold_pair (model : Analysis σ oracle)
    (l : Algebra σ α) (r : Algebra σ β) (fuel : Nat) (s : σ) :
    (model.fold (l.pair r) fuel s).map Prod.fst = model.fold l fuel s ∧
      (model.fold (l.pair r) fuel s).map Prod.snd = model.fold r fuel s :=
  ⟨model.fold_map (l.pair r) l Prod.fst rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl) fuel s,
    model.fold_map (l.pair r) r Prod.snd rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl) fuel s⟩

end Omegyu.Evm.Gas.Analysis
