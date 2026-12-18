import Omegyu.Logic.Storage

/-!
# Framing a write to a storage subtree

An update can touch many words and multiple arrays. Preserving all
outside leaves suffices to preserve the entire view of a sibling.
-/

namespace Omegyu.State

variable {e a : Shape} {s u : State}

theorem Kept.refl (p : Place e) (s : State) : Kept p s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem Kept.trans {p : Place e} {v : State} (h : Kept p s u) (g : Kept p u v) : Kept p s v :=
  ⟨fun q outside => (g.places q outside).trans (h.places q outside),
    g.logs.trans h.logs, g.calls.trans h.calls, g.balance.trans h.balance⟩

theorem Kept.lift {p : Place e} {q : Place a} (h : Kept p s u) (inside : p.Within q) :
    Kept q s u :=
  ⟨fun x out => h.places x (fun hx => out (hx.trans inside)), h.logs, h.calls, h.balance⟩

/-- A write inside a structure keeps what is outside it. -/
theorem kept_write (p : Place e) (s : State) {path : List Step}
    (inside : p.path <+: path) (σ : Ty) (v : σ.denote) :
    Kept p s (s.write p.region p.name path σ v) where
  places q outside := by
    apply State.read_write_of_ne
    by_cases r : q.region = p.region
    · by_cases n : q.name = p.name
      · exact .inr (.inr fun same => outside ⟨r, n, same ▸ inside⟩)
      · exact .inr (.inl n)
    · exact .inl r
  logs := State.logs_write _ _ _ _ _ _
  calls := State.calls_write _ _ _ _ _ _
  balance := State.balance_write _ _ _ _ _ _

def Separate (p : Place e) (q : Place a) : Prop :=
  ∀ {σ : Ty} {r : Place (.value σ)}, r.Within q → r.Within p → False

theorem Separate.below {p : Place e} {q : Place a} {b : Shape} {r : Place b}
    (h : Separate p q) (sub : r.Within q) : Separate p r :=
  fun inner => h (inner.trans sub)

mutual
theorem Kept.view {p : Place e} (h : Kept p s u) :
    {a : Shape} → (q : Place a) → Separate p q → u.view q = s.view q
  | .gap _, _, _ => rfl
  | .value _, q, sep => h.places q (sep (.refl q))
  | .map _ _, q, sep => by
    funext k
    exact h.view _ (sep.below (q.within_get k))
  | .prod _ _, q, sep => by
    simp only [State.view]
    rw [h.view _ (sep.below q.within_fst), h.view _ (sep.below q.within_snd)]
  | .list _, q, sep => by
    simp only [State.view]
    rw [h.places _ (sep q.within_count)]
    exact List.map_congr_left fun _ _ => h.view _ (sep.below (q.within_item _))
  | .sum alts, q, sep => by
    simp only [State.view]
    rw [h.places q.tag (sep ⟨rfl, rfl, List.prefix_refl _⟩)]
    exact h.alts q sep _ 0 alts

theorem Kept.alts {p : Place e} (h : Kept p s u) {a : Shape} (q : Place a)
    (sep : Separate p q) (tag : Nat) :
    (i : Nat) → (alts : List Shape) → u.viewAlts q tag i alts = s.viewAlts q tag i alts
  | _, [] => rfl
  | i, b :: bs => by
    simp only [viewAlts]
    rw [h.view (q.altAt i : Place b) (sep.below (q.within_altAt i)),
      h.alts q sep tag (i + 1) bs]
end

end Omegyu.State
