import Omegyu.Logic.Layout

/-!
# Ownership of the slots behind a stored value

A source write replaces one value at one path. An array or byte string
can write other slots reached by hashing a word of that value, recursively.
`Shape.Owns` identifies the source path responsible for each such trace.
The count of a storage list and the tag of a storage sum own one slot each.
In particular the count does not own the list's elements.
-/

namespace Omegyu

namespace Slot

/-- Continue a trace from its final slot. -/
def extend (t u : Trace) : Trace :=
  let v := shift t.2 u
  (t.1 ++ v.1, v.2)

theorem extend_nil (t : Trace) : extend ([], 0) t = t := by
  simp [extend, shift_zero]

theorem extend_shift (n : Nat) (t u : Trace) :
    extend (shift n t) u = shift n (extend t u) := by
  obtain ⟨hs, f⟩ := t
  cases hs
  · exact (shift_shift n f u).symm
  · rfl

theorem extend_hop (h : Hop) (t u : Trace) :
    extend (h :: t.1, t.2) u = (h :: (extend t u).1, (extend t u).2) := rfl

theorem extend_inj {t u v : Trace} (eq : extend t u = extend t v) : u = v := by
  simp only [extend, Prod.mk.injEq, List.append_cancel_left_eq] at eq
  exact shift_inj (Prod.ext eq.1 eq.2)

end Slot

namespace Shape

/-- A trace of a word belonging to the value at a source path. -/
inductive Owns : Shape → List Step → Ty → Slot.Trace → Prop
  | value {τ : Ty} {t : Slot.Trace} :
    Slot.first t < τ.size → Owns (.value τ) [] τ t
  | key {κ : Ty} {a : Shape} {ws : List U256} {path : List Step} {τ : Ty} {t : Slot.Trace} :
    Owns a path τ t → Owns (.map κ a) (.key ws :: path) τ (⟨ws, 0⟩ :: t.1, t.2)
  | fst {a b : Shape} {path : List Step} {τ : Ty} {t : Slot.Trace} :
    Owns a path τ t → Owns (.prod a b) (.fst :: path) τ t
  | snd {a b : Shape} {path : List Step} {τ : Ty} {t : Slot.Trace} :
    Owns b path τ t → Owns (.prod a b) (.snd :: path) τ (Slot.shift a.span t)
  | count {a : Shape} : Owns (.list a) [] .u256 ([], 0)
  | item {a : Shape} {i : U256} {path : List Step} {τ : Ty} {t : Slot.Trace} :
    Owns a path τ t → Owns (.list a) (.item i :: path) τ
      (⟨[], 0⟩ :: (Slot.shift (i.toNat * a.span) t).1, (Slot.shift (i.toNat * a.span) t).2)
  | tag {alts : List Shape} : Owns (.sum alts) [] .u256 ([], 0)
  | alt {alts : List Shape} {i : Nat} {a : Shape} {path : List Step} {τ : Ty} {t : Slot.Trace} :
    alts[i]? = some a → Owns a path τ t →
      Owns (.sum alts) (.alt i :: path) τ (Slot.shift 1 (Slot.shift (spans (alts.take i)) t))

namespace Owns

variable {S : Shape} {path path' : List Step} {τ σ : Ty} {t u : Slot.Trace}

theorem first (h : S.Owns path τ t) : Slot.first t < S.span := by
  induction h with
  | value bound => exact bound
  | key | count | tag | item => simp [Slot.first, span] <;> omega
  | fst _ ih | snd _ ih => simp only [span, Slot.first_shift]; omega
  | @alt alts i a _ _ _ get _ ih =>
    have := spans_take_add_le alts i get
    simp only [span, Slot.first_shift]
    omega

/-- Equal traces cannot belong to distinct source values. -/
theorem unique (h : S.Owns path τ t) (k : S.Owns path' σ u) (same : t = u) :
    path = path' ∧ τ = σ := by
  induction h generalizing path' σ u with
  | value => cases k; exact ⟨rfl, rfl⟩
  | key _ ih =>
    cases k with
    | key r =>
      simp only [Prod.mk.injEq, List.cons.injEq, Slot.Hop.mk.injEq, and_true] at same
      obtain ⟨⟨rfl, hops⟩, last⟩ := same
      obtain ⟨rfl, rfl⟩ := ih r (Prod.ext hops last)
      exact ⟨rfl, rfl⟩
  | fst h ih =>
    cases k with
    | fst r =>
      obtain ⟨rfl, rfl⟩ := ih r same
      exact ⟨rfl, rfl⟩
    | snd r =>
      have bound := h.first
      rw [same, Slot.first_shift] at bound
      omega
  | snd h ih =>
    cases k with
    | fst r =>
      have bound := r.first
      rw [← same, Slot.first_shift] at bound
      omega
    | snd r =>
      obtain ⟨rfl, rfl⟩ := ih r (Slot.shift_inj same)
      exact ⟨rfl, rfl⟩
  | tag =>
    cases k with
    | tag => exact ⟨rfl, rfl⟩
    | alt _ _ =>
      have := congrArg Slot.first same
      simp only [Slot.first_shift, Slot.first_nil] at this
      omega
  | @alt alts i a _ _ _ get h ih =>
    cases k with
    | tag =>
      have := congrArg Slot.first same
      simp only [Slot.first_shift, Slot.first_nil] at this
      omega
    | @alt _ j b _ _ _ get' r =>
      have firsts := congrArg Slot.first same
      simp only [Slot.first_shift] at firsts
      have := h.first
      have := r.first
      rcases Nat.lt_trichotomy i j with before | rfl | after
      · have := spans_take_add_le_take alts i j before get
        omega
      · obtain rfl : a = b := Option.some.inj (get.symm.trans get')
        obtain ⟨rfl, rfl⟩ := ih r (Slot.shift_inj (Slot.shift_inj same))
        exact ⟨rfl, rfl⟩
      · have := spans_take_add_le_take alts j i after get'
        omega
  | count =>
    cases k with
    | count => exact ⟨rfl, rfl⟩
    | item => simp at same
  | @item a i _ _ t h ih =>
    cases k with
    | count => simp at same
    | @item _ j _ _ u r =>
      simp only [Prod.mk.injEq, List.cons.injEq, true_and] at same
      have shifted : Slot.shift (i.toNat * a.span) t = Slot.shift (j.toNat * a.span) u :=
        Prod.ext same.1 same.2
      have firsts := congrArg Slot.first shifted
      simp only [Slot.first_shift] at firsts
      have eq := (Slot.index_eq h.first r.first firsts).1
      obtain rfl : i = j := BitVec.eq_of_toNat_eq eq
      obtain ⟨rfl, rfl⟩ := ih r (Slot.shift_inj shifted)
      exact ⟨rfl, rfl⟩

end Owns
end Shape

end Omegyu
