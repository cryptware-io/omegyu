import Omegyu.Compile.Law.Lower.Slot

/-!
# Ways to values in storage

`Route` relates a compiled storage path to its source evaluation. It
covers mapping keys, product members, sum tags and alternatives, list
lengths and list elements. Each key uses the words of a source variable.
A route reaches its value (`Route.reaches`) and no other
(`Route.reaches_eq`). The value owns its
physical words including those behind further hashes (`Route.direct`).
-/

namespace Omegyu

variable {V : Ty → Type}

theorem Shape.Alt.get : {alts : List Shape} → {a : Shape} → (m : Shape.Alt alts a) →
    alts[m.index]? = some a
  | _, _, .here => rfl
  | _, _, .there m => by simp [Shape.Alt.index, Shape.Alt.get m]

namespace Compile.Sim

/-- Steps toward a place of storage (`Toward`) from a structure of shape
`σ` to one of shape `ρ` whose words start at the slot they lead to, and the
way the source computes along them: each key's words are those of a source
variable.  A sum's tag and a list's count are
at the structure's own slot. -/
inductive Route (Γ : Pairs Ty.denote Words) :
    Shape → List (Toward Words) → List Step → Shape → Prop
  | nil {σ : Shape} : Route Γ σ [] [] σ
  | tag {alts : List Shape} : Route Γ (.sum alts) [] [] (.value .u256)
  | count {e : Shape} : Route Γ (.list e) [] [] (.value .u256)
  | item {e ρ : Shape} {i : U256} {ws : List Ir.Expr} {ks : List (Toward Words)}
    {way : List Step} : ⟨.u256, i, ws⟩ ∈ Γ → Route Γ e ks way ρ →
      Route Γ (.list e) (.item ws e.span :: ks) (.item i :: way) ρ
  | key {κ : Ty} {rest ρ : Shape} {k : κ.denote} {ws : List Ir.Expr} {ks : List (Toward Words)}
    {way : List Step} : ⟨κ, k, ws⟩ ∈ Γ →
      Route Γ rest ks way ρ → Route Γ (.map κ rest) (.key κ ws :: ks) (.key (κ.encode k) :: way) ρ
  | fst {a b ρ : Shape} {ks : List (Toward Words)} {way : List Step} :
    Route Γ a ks way ρ → Route Γ (.prod a b) ks (.fst :: way) ρ
  | snd {a b ρ : Shape} {ks : List (Toward Words)} {way : List Step} :
    Route Γ b ks way ρ → Route Γ (.prod a b) (.skip a.span :: ks) (.snd :: way) ρ
  | alt {alts : List Shape} {a ρ : Shape} {ks : List (Toward Words)} {way : List Step}
    (m : Shape.Alt alts a) : Route Γ a ks way ρ →
      Route Γ (.sum alts) (.skip (1 + Shape.spans (alts.take m.index)) :: ks)
        (.alt m.index :: way) ρ

namespace Route

variable {Γ : Pairs Ty.denote Words}

theorem mono {Γ' : Pairs Ty.denote Words} (sub : ∀ q ∈ Γ, q ∈ Γ') {σ ρ : Shape}
    {ks : List (Toward Words)} {way : List Step} (tw : Route Γ σ ks way ρ) :
    Route Γ' σ ks way ρ := by
  induction tw with
  | nil => exact .nil
  | tag => exact .tag
  | count => exact .count
  | item mem _ ih => exact .item (sub _ mem) ih
  | key mem _ ih => exact .key (sub _ mem) ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | alt m _ ih => exact .alt m ih

/-- An outer path and an inner path compose in both the compiler and
the source. The tag and count cases end at a scalar. -/
theorem append {σ ρ τ : Shape} {ks ls : List (Toward Words)} {way more : List Step}
    (outer : Route Γ σ ks way ρ) (inner : Route Γ ρ ls more τ) :
    Route Γ σ (ks ++ ls) (way ++ more) τ := by
  induction outer with
  | nil => exact inner
  | tag => cases inner; exact .tag
  | count => cases inner; exact .count
  | key mem _ ih => exact .key mem (ih inner)
  | item mem _ ih => exact .item mem (ih inner)
  | fst _ ih => exact .fst (ih inner)
  | snd _ ih => exact .snd (ih inner)
  | alt m _ ih => exact .alt m (ih inner)

/-- Steps to a value reach it. -/
theorem reaches {σ : Shape} {τ : Ty} {ks : List (Toward Words)} {way : List Step}
    (tw : Route Γ σ ks way (.value τ)) : σ.Reaches way τ := by
  generalize end_ : Shape.value τ = ρ at tw
  induction tw with
  | nil => subst end_; exact .value τ
  | tag => cases end_; exact .tag
  | count => cases end_; exact .count
  | item _ _ ih => exact .item (ih end_)
  | key _ _ ih => exact .key (ih end_)
  | fst _ ih => exact .fst (ih end_)
  | snd _ ih => exact .snd (ih end_)
  | alt m _ ih => exact .alt (Shape.Alt.get m) (ih end_)

/-- Steps to a value reach no other. -/
theorem reaches_eq {σ : Shape} {τ τ' : Ty} {ks : List (Toward Words)} {way : List Step}
    (tw : Route Γ σ ks way (.value τ)) (reaches : σ.Reaches way τ') : τ' = τ := by
  generalize end_ : Shape.value τ = ρ at tw
  induction tw generalizing τ' with
  | nil =>
    subst end_
    cases reaches with
    | value => rfl
    | inside within => cases within
  | tag => cases end_; cases reaches; rfl
  | count => cases end_; cases reaches; rfl
  | item _ _ ih => cases reaches with | item r => exact ih r end_
  | key _ _ ih => cases reaches with | key r => exact ih r end_
  | fst _ ih => cases reaches with | fst r => exact ih r end_
  | snd _ ih => cases reaches with | snd r => exact ih r end_
  | alt m _ ih =>
    cases reaches with
    | alt get r =>
      obtain rfl := Option.some.inj ((Shape.Alt.get m).symm.trans get)
      exact ih r end_

/-- A route to a whole value owns every physical word below it.
A list count and a sum tag are scalars, so the only trace is empty. -/
theorem direct {σ : Shape} {τ : Ty} {ks : List (Toward Words)} {way : List Step}
    (tw : Route Γ σ ks way (.value τ)) : σ.Direct way τ := by
  refine ⟨tw.reaches, ?_⟩
  intro t lt flat
  generalize end_ : Shape.value τ = ρ at tw
  induction tw with
  | nil =>
    subst end_
    rw [Shape.trace_nil, Slot.extend_nil]
    exact .value lt
  | tag | count =>
    cases end_
    have eq : t = ([], 0) :=
      Prod.ext (flat rfl) (by
        have := flat rfl
        obtain ⟨hs, f⟩ := t
        change hs = [] at this
        subst hs
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt))
    rw [Shape.trace_nil, Slot.extend_nil, eq]
    first | exact .tag | exact .count
  | item _ _ ih =>
    simp only [Shape.trace, Slot.extend_hop, Slot.extend_shift]
    exact .item (ih end_)
  | key _ _ ih =>
    simp only [Shape.trace, Slot.extend_hop]
    exact .key (ih end_)
  | fst _ ih => exact .fst (ih end_)
  | snd _ ih =>
    rw [Shape.trace, Slot.extend_shift]
    exact .snd (ih end_)
  | @alt alts a _ _ _ m _ ih =>
    rw [Shape.trace, Shape.traceAlts_get alts m.index m.get, Slot.extend_shift, Slot.extend_shift]
    exact .alt m.get (ih end_)

end Route

end Compile.Sim
end Omegyu
