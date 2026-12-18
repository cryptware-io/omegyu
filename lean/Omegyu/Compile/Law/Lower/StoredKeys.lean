import Omegyu.Compile.Law.Lower.Expressions
import Omegyu.Compile.Law.Lower.StoredRoute

/-!
# The keys on a way into storage

`keys_route` computes the keys of a path in source order and supplies
a `Route` to the destination. Each key is represented by the words
of a source variable, as required by `Path.eval`.

Mutations the proofs reject, on 2026-12-13, each made to copies of the
definitions with the proofs' text unchanged (the copies unchanged pass):

| Change | Rejected by |
|---|---|
| `Path.toward` of an alternative skips no slot for the tag | `keys_route` |
| Use a stride of one for every list element | `keys_route` |
| Replace the list index with zero | `keys_route` |
-/

namespace Omegyu.Compile.Sim

open LowerM

namespace Setting

variable {S : Setting}

/-- The code of the keys on a way computes them in order and hands on steps
toward the place, along the way the source computes. -/
theorem keys_route {Γ : Pairs Ty.denote Words} {top σ : Shape} {p₁ : Path Ty.denote top σ}
    {p₂ : Path Words top σ} (rel : Path.Related Γ p₁ p₂) :
    ∀ (Γ' : Pairs Ty.denote Words), (∀ q ∈ Γ, q ∈ Γ') → ∀ (g : Lowering)
      (use : List (Toward Words) → LowerM Ir.Code) (P : List Step → State → Prop)
      (R : List Step → State → Except Failure (S.β × State)), S.Ready g → Below Γ' g.nextVar →
      (∀ Γ'' ks way g₁, (∀ q ∈ Γ', q ∈ Γ'') → g.Le g₁ → Below Γ'' g₁.nextVar →
        Route Γ'' top ks way σ →
        Sat (use ks) g₁ fun code g₂ =>
          S.Runs Γ'' g₂.scratch code (fun st => p₁.eval S.ctx = .ok way ∧ P way st) (R way)) →
      Sat (keys p₂.toward use) g fun code g' =>
        S.Runs Γ' g'.scratch code (fun st => ∀ way, p₁.eval S.ctx = .ok way → P way st)
          fun st => (p₁.eval S.ctx).bind (R · st) := by
  induction rel with
  | here =>
    intro Γ' _ g use P R ready below cont
    simp only [Path.toward, keys]
    refine (cont Γ' [] [] g (fun _ m => m) (.refl g) below .nil).mono fun code g' runs =>
      runs.conv ?_ ?_
    · intro st hold
      exact ⟨rfl, hold [] rfl⟩
    · intro st _
      rfl
  | @key κ rest q₁ q₂ k₁ k₂ _ relk ih =>
    intro Γ' sub g use P R ready below cont
    simp only [Path.toward]
    rw [keys_append]
    refine (ih Γ' sub g _
      (fun way st => ∀ v, k₁.eval S.ctx = .ok v → P (way ++ [.key (κ.encode v)]) st)
      (fun way st => (k₁.eval S.ctx).bind fun v => R (way ++ [.key (κ.encode v)]) st)
      ready below ?_).mono fun code g' runs => runs.conv ?_ ?_
    · intro Γ'' ks way g₁ sub' le₁ below₁ tw
      simp only [keys]
      refine (expr_ok relk Γ'' (fun q m => sub' q (sub q m)) g₁ _
        (fun v st => (Path.key q₁ k₁).eval S.ctx = .ok (way ++ [.key (κ.encode v)]) ∧
          P (way ++ [.key (κ.encode v)]) st)
        (fun v st => R (way ++ [.key (κ.encode v)]) st) false (ready.mono le₁) below₁ ?_).mono
        fun code g₂ runs => runs.conv ?_ fun _ _ => rfl
      · intro ws g₂ le₂ reads
        refine Sat.forall (someOf κ) fun v => ?_
        exact cont (⟨κ, v, ws⟩ :: Γ'') (ks ++ [.key κ ws]) (way ++ [.key (κ.encode v)]) g₂
          (fun q m => List.mem_cons_of_mem _ (sub' q m)) (le₁.trans le₂)
          (Below.cons reads (below₁.mono le₂.vars))
          ((tw.mono fun q m => List.mem_cons_of_mem _ m).append
            (.key List.mem_cons_self .nil))
      · intro st hold v hv
        exact ⟨by simp only [Path.eval, hold.1, hv]; rfl, hold.2 v hv⟩
    · intro st hold way eq v hv
      exact hold _ (by simp only [Path.eval, eq, hv]; rfl)
    · intro st _
      simp only [Path.eval]
      cases q₁.eval S.ctx <;> try rfl
      cases k₁.eval S.ctx <;> rfl
  | @fst a b q₁ q₂ _ ih =>
    intro Γ' sub g use P R ready below cont
    simp only [Path.toward]
    refine (ih Γ' sub g use (fun way st => P (way ++ [.fst]) st)
      (fun way st => R (way ++ [.fst]) st) ready below ?_).mono fun code g' runs => runs.conv ?_ ?_
    · intro Γ'' ks way g₁ sub' le₁ below₁ tw
      refine (cont Γ'' ks (way ++ [.fst]) g₁ sub' le₁ below₁
        (by simpa using tw.append (.fst .nil))).mono
        fun code g₂ runs => runs.conv ?_ fun _ _ => rfl
      intro st hold
      exact ⟨by simp only [Path.eval, hold.1]; rfl, hold.2⟩
    · intro st hold way eq
      exact hold _ (by simp only [Path.eval, eq]; rfl)
    · intro st _
      simp only [Path.eval]
      cases q₁.eval S.ctx <;> rfl
  | @snd a b q₁ q₂ _ ih =>
    intro Γ' sub g use P R ready below cont
    simp only [Path.toward]
    rw [keys_append]
    simp only [keys]
    refine (ih Γ' sub g _ (fun way st => P (way ++ [.snd]) st)
      (fun way st => R (way ++ [.snd]) st) ready below ?_).mono fun code g' runs => runs.conv ?_ ?_
    · intro Γ'' ks way g₁ sub' le₁ below₁ tw
      refine (cont Γ'' (ks ++ [.skip a.span]) (way ++ [.snd]) g₁ sub' le₁ below₁
        (tw.append (.snd .nil))).mono fun code g₂ runs => runs.conv ?_ fun _ _ => rfl
      intro st hold
      exact ⟨by simp only [Path.eval, hold.1]; rfl, hold.2⟩
    · intro st hold way eq
      exact hold _ (by simp only [Path.eval, eq]; rfl)
    · intro st _
      simp only [Path.eval]
      cases q₁.eval S.ctx <;> rfl
  | @alt alts a q₁ q₂ m _ ih =>
    intro Γ' sub g use P R ready below cont
    simp only [Path.toward]
    rw [keys_append]
    simp only [keys]
    refine (ih Γ' sub g _ (fun way st => P (way ++ [.alt m.index]) st)
      (fun way st => R (way ++ [.alt m.index]) st) ready below ?_).mono
      fun code g' runs => runs.conv ?_ ?_
    · intro Γ'' ks way g₁ sub' le₁ below₁ tw
      refine (cont Γ'' (ks ++ [.skip (1 + Shape.spans (alts.take m.index))])
        (way ++ [.alt m.index]) g₁ sub' le₁ below₁ (tw.append (.alt m .nil))).mono
        fun code g₂ runs => runs.conv ?_ fun _ _ => rfl
      intro st hold
      exact ⟨by simp only [Path.eval, hold.1]; rfl, hold.2⟩
    · intro st hold way eq
      exact hold _ (by simp only [Path.eval, eq]; rfl)
    · intro st _
      simp only [Path.eval]
      cases q₁.eval S.ctx <;> rfl
  | @tag alts q₁ q₂ _ ih =>
    intro Γ' sub g use P R ready below cont
    exact ih Γ' sub g use P R ready below fun Γ'' ks way g₁ sub' le₁ below₁ tw =>
      cont Γ'' ks way g₁ sub' le₁ below₁ (by simpa using tw.append .tag)
  | @count e q₁ q₂ _ ih =>
    intro Γ' sub g use P R ready below cont
    exact ih Γ' sub g use P R ready below fun Γ'' ks way g₁ sub' le₁ below₁ tw =>
      cont Γ'' ks way g₁ sub' le₁ below₁ (by simpa using tw.append .count)
  | @item rest q₁ q₂ k₁ k₂ _ relk ih =>
    intro Γ' sub g use P R ready below cont
    simp only [Path.toward]
    rw [keys_append]
    refine (ih Γ' sub g _
      (fun way st => ∀ v, k₁.eval S.ctx = .ok v → P (way ++ [.item v]) st)
      (fun way st => (k₁.eval S.ctx).bind fun v => R (way ++ [.item v]) st)
      ready below ?_).mono fun code g' runs => runs.conv ?_ ?_
    · intro Γ'' ks way g₁ sub' le₁ below₁ tw
      simp only [keys]
      refine (expr_ok relk Γ'' (fun q m => sub' q (sub q m)) g₁ _
        (fun v st => (Path.item q₁ k₁).eval S.ctx = .ok (way ++ [.item v]) ∧
          P (way ++ [.item v]) st)
        (fun v st => R (way ++ [.item v]) st) false (ready.mono le₁) below₁ ?_).mono
        fun code g₂ runs => runs.conv ?_ fun _ _ => rfl
      · intro ws g₂ le₂ reads
        refine Sat.forall (someOf .u256) fun v => ?_
        exact cont (⟨.u256, v, ws⟩ :: Γ'') (ks ++ [.item ws rest.span]) (way ++ [.item v]) g₂
          (fun q m => List.mem_cons_of_mem _ (sub' q m)) (le₁.trans le₂)
          (Below.cons reads (below₁.mono le₂.vars))
          ((tw.mono fun q m => List.mem_cons_of_mem _ m).append (.item List.mem_cons_self .nil))
      · intro st hold v hv
        exact ⟨by simp only [Path.eval, hold.1, hv]; rfl, hold.2 v hv⟩
    · intro st hold way eq v hv
      exact hold _ (by simp only [Path.eval, eq, hv]; rfl)
    · intro st _
      simp only [Path.eval]
      cases q₁.eval S.ctx <;> try rfl
      cases k₁.eval S.ctx <;> rfl

end Setting
end Omegyu.Compile.Sim
