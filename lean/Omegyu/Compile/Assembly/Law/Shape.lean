import Omegyu.Compile.Assembly.Law.Step

/-!
# What a walk records, step by step

Each step of the walk (`Omegyu/Compile/Assembly/Check/Walk.lean`) records
at most one effect, with how deep the start was read when it ran; reads the
start no shallower; and records each new use of a value of the start with
the number of effects so far (`Side.Step`).  So along a walk from a fresh
state there is a depth for each effect (`Side.Inv`), the depth recorded for
an effect bounds every depth read before it (`Path.base_le`), and a use
recorded after `k` effects counts at least `k`.

Mutations, each made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| a halt forgets the depths recorded, `operate_other` restated to match [^1] | `operate_shape` |

[^1]: and `Law/Stop`, which rejects it first, left out.
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Atom Label)

/-- What one step of the walk changes. -/
structure Side.Step (s s' : Side) : Prop where
  effects : (s'.effects = s.effects ∧ s'.needs = s.needs) ∨
    ∃ e, s'.effects = s.effects.push e ∧ s'.needs = s.needs.push s'.base
  base : s.base ≤ s'.base
  uses : ∃ more, s'.uses = more ++ s.uses ∧ ∀ u ∈ more, u.2 = s.effects.size

/-- A state recorded along a walk from a fresh state: a depth for each
effect, and uses counted no more than the effects so far. -/
structure Side.Inv (s : Side) : Prop where
  needs : s.needs.size = s.effects.size
  uses : ∀ u ∈ s.uses, u.2 ≤ s.effects.size

theorem Side.Step.same {s s' : Side} (e : s'.effects = s.effects) (n : s'.needs = s.needs)
    (b : s.base ≤ s'.base) (u : s'.uses = s.uses) : Side.Step s s' :=
  ⟨.inl ⟨e, n⟩, b, ⟨[], by simp [u], by simp⟩⟩

theorem Side.Step.grows {s s' : Side} (h : Side.Step s s') : Side.Grows s s' := by
  obtain ⟨eff, base, ⟨more, hu, hk⟩⟩ := h
  refine ⟨?_, ?_, base, ⟨more, hu, fun u m => Nat.le_of_eq (hk u m).symm⟩⟩
  · rcases eff with ⟨e, -⟩ | ⟨x, e, -⟩
    · exact ⟨#[], by simp [e]⟩
    · exact ⟨#[x], by simp [e]⟩
  · rcases eff with ⟨-, n⟩ | ⟨x, -, n⟩
    · exact ⟨#[], by simp [n]⟩
    · exact ⟨#[s'.base], by simp [n]⟩

theorem Side.Step.inv {s s' : Side} (h : Side.Step s s') (i : Side.Inv s) : Side.Inv s' := by
  obtain ⟨eff, -, ⟨more, hu, hk⟩⟩ := h
  rcases eff with ⟨e, n⟩ | ⟨x, e, n⟩
  · refine ⟨by rw [e, n, i.needs], fun u m => ?_⟩
    rw [hu] at m
    rw [e]
    rcases List.mem_append.mp m with m | m
    · exact Nat.le_of_eq (hk u m)
    · exact i.uses u m
  · refine ⟨by simp [e, n, i.needs], fun u m => ?_⟩
    rw [hu] at m
    rw [e, Array.size_push]
    rcases List.mem_append.mp m with m | m
    · rw [hk u m]; omega
    · have := i.uses u m; omega

theorem Side.Inv.fresh (pc : Nat) : Side.Inv { pc } := ⟨rfl, by simp⟩

theorem Side.Step.congr {s s₁ s₂ : Side} (h : Side.Step s s₁) (e : s₂.effects = s₁.effects)
    (n : s₂.needs = s₁.needs) (b : s₂.base = s₁.base) (u : s₂.uses = s₁.uses) :
    Side.Step s s₂ := by
  obtain ⟨eff, base, uses⟩ := h
  exact ⟨by rw [e, n, b]; exact eff, by rw [b]; exact base, by rw [u]; exact uses⟩

theorem Side.Step.jump {s s' : Side} (h : Side.Step s s') (pc : Nat) :
    Side.Step s { s' with pc } :=
  h.congr rfl rfl rfl rfl

theorem Side.Step.next' {s s' : Side} (h : Side.Step s s') : Side.Step s s'.next :=
  h.congr rfl rfl rfl rfl

theorem Side.Step.push {s s' : Side} (h : Side.Step s s') (x : Sym) :
    Side.Step s (s'.push x).next :=
  h.congr rfl rfl rfl rfl

/-- The step of an operation other than a push or `JUMPDEST`. -/
theorem operate_shape {s s' : Side} {o : Op} {k : Ctrl}
    (h : operate s o = .next s' ∨ operate s o = .ctrl s' k) :
    Side.Step s s' := by
  by_cases hp : ∃ n v, o = .push n v
  · obtain ⟨n, v, rfl⟩ := hp
    rcases h with h | h <;> cases h
    exact .same rfl rfl (Nat.le_refl _) rfl
  by_cases hj : o = .jumpdest
  · subst hj
    rcases h with h | h <;> cases h
    exact .same rfl rfl (Nat.le_refl _) rfl
  rw [operate_other s (fun n v e => hp ⟨n, v, e⟩) hj] at h
  generalize ht : s.take o.takes = p at h
  obtain ⟨args, s₁⟩ := p
  obtain ⟨-, teff, tneeds, tuses, tbase⟩ := Side.take_fields s o.takes
  rw [ht] at teff tneeds tuses tbase
  simp only at h teff tneeds tuses tbase
  cases hu : s₁.useAll args with
  | none => rcases h with h | h <;> simp [hu] at h
  | some s₂ =>
    obtain ⟨-, -, ubase, ueff, uneeds, ⟨more, umore, ucount⟩, -, -⟩ := Side.useAll_fields hu
    have uses : ∃ more, s₂.uses = more ++ s.uses ∧ ∀ u ∈ more, u.2 = s.effects.size :=
      ⟨more, by rw [umore, tuses], fun u m => by rw [(ucount u m).1, teff]⟩
    have base : s.base ≤ s₂.base := by rw [ubase]; exact tbase
    simp only [hu] at h
    have pre : Side.Step s s₂ :=
      ⟨.inl ⟨ueff.trans teff, uneeds.trans tneeds⟩, base, uses⟩
    split at h
    · rcases h with h | h <;> cases h
      exact pre
    split at h
    · split at h <;> rcases h with h | h <;> cases h
      exact pre.push _
    · rcases h with h | h <;> cases h
      rcases Side.effect_eq s₂ o args with e | ⟨a, x, -, -, -, e⟩ <;> rw [e]
      · obtain ⟨-, rbase, ruses, reff, rneeds⟩ := Side.record_fields s₂ o args
        refine ⟨.inr ⟨⟨o, args⟩, by rw [reff, ueff, teff], ?_⟩, by rw [rbase]; exact base, ?_⟩
        · rw [rneeds, uneeds, tneeds, rbase]
        · rw [ruses]; exact uses
      · exact pre.push x

/-- A step of the walk that goes on or ends the stretch. -/
theorem step_shape {atoms : Array Atom} {s s' : Side} {k : Ctrl}
    (h : step atoms s = .next s' ∨ step atoms s = .ctrl s' k) : Side.Step s s' := by
  rw [step] at h
  split at h
  · rcases h with h | h <;> cases h
  · rcases h with h | h <;> cases h
    exact .same rfl rfl (Nat.le_refl _) rfl
  · rcases h with h | h <;> cases h
    exact .same rfl rfl (Nat.le_refl _) rfl
  · rcases h with h | h <;> cases h
    exact .same rfl rfl (Nat.le_refl _) rfl
  · next o hl =>
    split at h
    · split at h <;> rcases h with h | h <;> cases h
      next ht =>
      obtain ⟨-, e, n, u, b⟩ := Side.take_fields s 1
      rw [ht] at e n u b
      exact .same e n b u
    · split at h
      · next t c s₁ ht =>
        obtain ⟨-, e, n, u, b⟩ := Side.take_fields s 2
        rw [ht] at e n u b
        simp only at e n u b
        split at h
        · next s₂ hu =>
          rcases h with h | h <;> cases h
          obtain ⟨-, -, ubase, ueff, uneeds, ⟨more, umore, ucount⟩, -, -⟩ := Side.use_fields hu
          exact ⟨.inl ⟨ueff.trans e, uneeds.trans n⟩, by rw [ubase]; exact b,
            ⟨more, by rw [umore, u], fun x m => by rw [(ucount x m).1, e]⟩⟩
        · rcases h with h | h <;> cases h
      · rcases h with h | h <;> cases h
    · rcases h with h | h <;> cases h
    · cases o <;> simp only at h <;> (try (rcases h with h | h <;> cases h; done))
      · rcases h with h | h <;> cases h
        obtain ⟨-, e, n, u, b⟩ := Side.take_fields s 1
        exact .same e n b u
      · split at h <;> rcases h with h | h <;> cases h
        obtain ⟨-, e, n, u, b⟩ := Side.fill_fields s _
        exact .same e n b u
      · split at h
        · split at h <;> rcases h with h | h <;> cases h
          obtain ⟨-, e, n, u, b⟩ := Side.fill_fields s _
          exact .same e n b u
        · rcases h with h | h <;> cases h
    · exact operate_shape h

/-- The step that ends a stretch records no effect. -/
theorem step_shape_ctrl {atoms : Array Atom} {s s' : Side} {k : Ctrl}
    (h : step atoms s = .ctrl s' k) : s'.effects = s.effects ∧ s'.needs = s.needs := by
  rw [step] at h
  split at h
  · cases h
  · cases h
  · cases h
  · cases h
  · next o hl =>
    split at h
    · split at h
      · next ht =>
        cases h
        obtain ⟨-, e, n, -, -⟩ := Side.take_fields s 1
        rw [ht] at e n
        exact ⟨e, n⟩
      · cases h
    · split at h
      · next t c s₁ ht =>
        obtain ⟨-, e, n, -, -⟩ := Side.take_fields s 2
        rw [ht] at e n
        simp only at e n
        split at h
        · next s₂ hu =>
          cases h
          obtain ⟨-, -, -, ueff, uneeds, -, -, -⟩ := Side.use_fields hu
          exact ⟨ueff.trans e, uneeds.trans n⟩
        · cases h
      · cases h
    · cases h
    · cases o <;> simp only at h <;> (try split at h) <;> (try split at h) <;> cases h
    · by_cases hp : ∃ n v, o = .push n v
      · obtain ⟨n, v, rfl⟩ := hp
        cases h
      by_cases hj : o = .jumpdest
      · subst hj
        cases h
      rw [operate_other s (fun n v e => hp ⟨n, v, e⟩) hj] at h
      generalize ht : s.take o.takes = p at h
      obtain ⟨args, s₁⟩ := p
      obtain ⟨-, teff, tneeds, -, -⟩ := Side.take_fields s o.takes
      rw [ht] at teff tneeds
      simp only at h teff tneeds
      cases hu : s₁.useAll args with
      | none => simp [hu] at h
      | some s₂ =>
        obtain ⟨-, -, -, ueff, uneeds, -, -, -⟩ := Side.useAll_fields hu
        simp only [hu] at h
        split at h
        · cases h
          exact ⟨ueff.trans teff, uneeds.trans tneeds⟩
        split at h
        · split at h <;> cases h
        · cases h

end Omegyu.Compile.Assembly.Check
