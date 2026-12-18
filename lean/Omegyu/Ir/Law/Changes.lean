import Omegyu.Ir.Changes

/-! # Composition and observations of a finite change set -/

namespace Omegyu.Ir.Changes

variable {α : Type} {p q : Changes}

private theorem ext (eq : ∀ k, p.delta k = q.delta k) : p = q := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  specialize eq k
  unfold delta at eq
  generalize p[k]? = a at *
  generalize q[k]? = b at *
  rcases a with _ | ⟨v, hv⟩ <;> rcases b with _ | ⟨u, hu⟩ <;> simp only [bits] at eq
  · rfl
  · exact absurd eq.symm hu
  · exact absurd eq hv
  · cases eq; rfl

theorem recorded (p : Changes) (k old new i : U256) :
    (p.record k old new).delta i =
      if i = k then p.delta i ^^^ old ^^^ new else p.delta i := by
  simp only [delta, record, Std.ExtTreeMap.getElem?_alter,
    Std.LawfulEqCmp.compare_eq_iff_eq]
  by_cases h : i = k
  · subst i
    simp [nonzero]
    split <;> simp_all [bits]
  · simp [h, Ne.symm h]

theorem unchanged (p : Changes) (k v : U256) : p.record k v v = p := by
  apply ext
  intro i
  simp [recorded, BitVec.xor_assoc]

theorem overwrite (p : Changes) (k x y z : U256) :
    (p.record k x y).record k y z = p.record k x z := by
  apply ext
  intro i
  by_cases eq : i = k <;> simp [recorded, eq, BitVec.xor_assoc]

theorem replay (p : Changes) (load : α → U256 → U256) (store : α → U256 → U256 → α)
    (same : ∀ s k v i, load (store s k v) i = if i = k then v else load s i)
    (base : α) (i : U256) :
    load (p.applyTo load store base) i = load base i ^^^ p.delta i := by
  classical
  unfold applyTo
  suffices ∀ l : List (U256 × { d : U256 // d ≠ 0 }), l ⊆ p.toList →
      load (l.foldr (fun (k, d) s => store s k (load base k ^^^ d.val)) base) i =
        if ∃ d, (i, d) ∈ l then load base i ^^^ p.delta i else load base i by
    rw [this p.toList (List.Subset.refl _)]
    simp only [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, delta]
    cases p[i]? <;> simp [bits]
  intro l
  induction l with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨k, d⟩ := head
    intro sub
    rw [List.foldr_cons, same]
    by_cases eq : i = k
    · subst i
      have entry := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (sub (.head _))
      simp [delta, entry, bits]
    · rw [ite_eq_right eq, ih (fun _ h => sub (.tail _ h))]
      simp [eq]

theorem preserve (p : Changes) (load : α → U256 → U256) (store : α → U256 → U256 → α)
    (observe : α → U256) (same : ∀ s k v, observe (store s k v) = observe s)
    (base : α) : observe (p.applyTo load store base) = observe base := by
  unfold applyTo
  induction p.toList with
  | nil => rfl
  | cons head tail ih => rw [List.foldr_cons, same]; exact ih

end Omegyu.Ir.Changes
