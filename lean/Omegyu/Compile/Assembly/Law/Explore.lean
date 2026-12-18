import Omegyu.Compile.Assembly.Law.Shape
import Omegyu.Compile.Assembly.Law.Code

/-!
# What a checked stretch consists of

`runOpt` walks the optimised code from a pair through steps that go on
(`Path`) to the step that ends its stretch.  `follow` walks the original
beside it (`Trail`): steps that go on, each effect the one the optimised
code makes at the same place, jumps to labels and conditional jumps on
literals, to the point it stops at or to the step that ends its own
stretch.  `explore` succeeds with the pairs a stretch needs only after both
walks, the comparisons of effects, depths and uses, and `finish`
(`explore_ok`).

Mutations, each made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `follow` skips the first effect comparison when the effect list is empty | `follow_trail` (rechecked 2026-12-18) |
| `explore` does not compare the number of effects | `explore_ok` |
| `explore` does not compare the depth of the last effect | `explore_ok` |
| `explore` accepts reading one value deeper at the end | `explore_ok` |
| `explore` accepts a use one effect later in the original | `explore_ok` |
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Atom Label)

/-- Steps of the walk that go on, from one state to another. -/
inductive Path (atoms : Array Atom) : Side → Side → Prop where
  | refl (s : Side) : Path atoms s s
  | cons {s s' t : Side} : step atoms s = .next s' → Path atoms s' t → Path atoms s t

/-- The original's walk beside the optimised code's stretch that ends at
`o`: steps that go on, each new effect `o`'s at the same place, jumps to
labels and conditional jumps on literals. -/
inductive Trail (c : Code) (o : Side) : Side → Side → Prop where
  | refl (s : Side) : Trail c o s s
  | next {s s' t : Side} : step c.atoms s = .next s' →
      (s.effects.size < s'.effects.size → o.effects[s.effects.size]? = s'.effects.back?) →
      Trail c o s' t → Trail c o s t
  | jump {s s' t : Side} {l : Label} {p : Nat} :
      step c.atoms s = .ctrl s' (.jump (.label l)) → c.target l = some p →
      Trail c o { s' with pc := p } t → Trail c o s t
  | fall {s s' t : Side} {l : Label} :
      step c.atoms s = .ctrl s' (.branch (.label l) (.word 0)) → Trail c o s'.next t →
      Trail c o s t
  | take {s s' t : Side} {l : Label} {w : U256} {p : Nat} :
      step c.atoms s = .ctrl s' (.branch (.label l) (.word w)) → w ≠ 0 →
      c.target l = some p → Trail c o { s' with pc := p } t → Trail c o s t

theorem step_shape_next {atoms : Array Atom} {s s' : Side} (h : step atoms s = .next s') :
    Side.Step s s' :=
  step_shape (k := .halt .stop []) (.inl h)

theorem Path.grows {atoms : Array Atom} {s t : Side} (h : Path atoms s t) :
    Side.Grows s t ∧ (Side.Inv s → Side.Inv t) := by
  induction h with
  | refl s => exact ⟨.refl s, id⟩
  | cons hs _ ih =>
    have st := step_shape_next hs
    exact ⟨st.grows.trans ih.1, fun i => ih.2 (st.inv i)⟩

theorem Trail.grows {c : Code} {o s t : Side} (h : Trail c o s t) :
    Side.Grows s t ∧ (Side.Inv s → Side.Inv t) := by
  induction h with
  | refl s => exact ⟨.refl s, id⟩
  | next hs _ _ ih =>
    have st := step_shape_next hs
    exact ⟨st.grows.trans ih.1, fun i => ih.2 (st.inv i)⟩
  | @jump _ _ _ _ p hs _ _ ih | @take _ _ _ _ _ p hs _ _ _ ih =>
    have st := (step_shape (.inr hs)).jump p
    exact ⟨st.grows.trans ih.1, fun i => ih.2 (st.inv i)⟩
  | fall hs _ ih =>
    have st := (step_shape (.inr hs)).next'
    exact ⟨st.grows.trans ih.1, fun i => ih.2 (st.inv i)⟩

/-- The depth recorded for an effect bounds every depth read before it. -/
theorem Path.base_le {atoms : Array Atom} {s t : Side} (h : Path atoms s t) (i : Side.Inv s)
    (lt : s.effects.size < t.effects.size) : s.base ≤ t.needs.getD s.effects.size t.base := by
  induction h with
  | refl s => omega
  | cons hs rest ih =>
    next s s' t =>
    have st := step_shape_next hs
    have i' := st.inv i
    rcases st.effects with ⟨e, n⟩ | ⟨x, e, n⟩
    · have := ih i' (by rw [e]; exact lt)
      rw [e] at this
      exact Nat.le_trans st.base this
    · have size : s.effects.size < s'.needs.size := by rw [n]; simp [i.needs]
      obtain ⟨-, ⟨mn, hmn⟩, -, -⟩ := rest.grows.1
      have get : t.needs[s.effects.size]? = some s'.base := by
        rw [hmn, Array.getElem?_append_left size, n, ← i.needs]
        simp
      rw [Array.getD_eq_getD_getElem?, get]
      exact st.base

/-- `runOpt` walks to the step that ends the stretch. -/
theorem runOpt_path {c : Code} {fuel : Nat} {s o : Side} {oc : Ctrl}
    (h : runOpt c fuel s = .ok (o, oc)) :
    ∃ t, Path c.atoms s t ∧ step c.atoms t = .ctrl o oc := by
  induction fuel generalizing s with
  | zero => cases h
  | succ fuel ih =>
    simp only [runOpt] at h
    split at h
    · next s' hs =>
      obtain ⟨t, path, end_⟩ := ih h
      exact ⟨t, .cons hs path, end_⟩
    · next s' k hs =>
      cases h
      exact ⟨_, .refl _, hs⟩
    · cases h

/-- How `follow` stops: at a point with the optimised code's effects and a
related stack, when that code jumps to a label, or at the step that ends
the original's stretch. -/
def Ends (c : Code) (o : Side) (oc : Ctrl) (t r : Side) : Option Ctrl → Prop
  | none => r = t ∧ oc.toLabel = true ∧ t.effects.size = o.effects.size ∧
      (related t o).isSome = true
  | some k => step c.atoms t = .ctrl r k

/-- `follow` walks the original beside the optimised code. -/
theorem follow_trail {c : Code} {o : Side} {oc : Ctrl} {fuel : Nat} {s r : Side}
    {rc : Option Ctrl} (h : follow c o oc fuel s = .ok (r, rc)) :
    ∃ t, Trail c o s t ∧ Ends c o oc t r rc := by
  induction fuel generalizing s with
  | zero => cases h
  | succ fuel ih =>
    simp only [follow] at h
    split at h
    · next stop =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at stop
      obtain ⟨⟨⟨jump, size⟩, stacks⟩, _⟩ := stop
      exact ⟨_, .refl _, rfl, jump, size, stacks⟩
    · split at h
      · cases h
      · next s' hs =>
        split at h
        · next grew =>
          split at h
          · next same =>
            obtain ⟨t, tr, e⟩ := ih h
            refine ⟨t, .next hs (fun _ => ?_) tr, e⟩
            simpa using same
          · cases h
        · next grew =>
          obtain ⟨t, tr, e⟩ := ih h
          exact ⟨t, .next hs (fun lt => absurd lt grew) tr, e⟩
      · next s' k hs =>
        split at h
        · next l =>
          split at h
          · next p hp =>
            obtain ⟨t, tr, e⟩ := ih h
            exact ⟨t, .jump hs hp tr, e⟩
          · cases h
        · next l w =>
          split at h
          · cases h
            exact ⟨_, .refl _, hs⟩
          split at h
          · next zero =>
            subst zero
            obtain ⟨t, tr, e⟩ := ih h
            exact ⟨t, .fall hs tr, e⟩
          · next nz =>
            split at h
            · next p hp =>
              obtain ⟨t, tr, e⟩ := ih h
              exact ⟨t, .take hs nz hp tr, e⟩
            · cases h
        · cases h
          exact ⟨_, .refl _, hs⟩

theorem lookup_mem {l : List (Nat × Nat)} {j c : Nat} (h : l.lookup j = some c) :
    (j, c) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.lookup] at h
    split at h
    · next e =>
      cases h
      simp only [beq_iff_eq] at e
      subst e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem zip_le {a b : Array Nat} (h : (a.zip b).all (fun p => p.1 ≤ p.2) = true)
    {k : Nat} (ha : k < a.size) (hb : k < b.size) : a[k] ≤ b[k] := by
  rw [Array.all_eq_true] at h
  have := h k (by simp; omega)
  simpa using this

/-- What a stretch checked from a pair consists of. -/
structure Explored (orig opt : Code) (p q : Nat) (needed : List (Nat × Nat)) where
  intro ::
  o : Side
  oc : Ctrl
  r : Side
  rc : Option Ctrl
  to : Side
  tr : Side
  path : Path opt.atoms { pc := q } to
  last : step opt.atoms to = .ctrl o oc
  trail : Trail orig o { pc := p } tr
  ends : Ends orig o oc tr r rc
  effects : r.effects.size = o.effects.size
  needs : ∀ k, k ≤ o.effects.size → o.needs.getD k o.base ≤ r.needs.getD k r.base
  uses : ∀ j k, (j, k) ∈ o.uses → ∃ k', k' ≤ k ∧ (j, k') ∈ r.uses
  progress : progress opt p q oc r rc = true
  finish : finish orig opt o oc r rc = .ok needed

theorem Explored.shrinks {orig opt : Code} {p q : Nat} {needed : List (Nat × Nat)}
    (X : Explored orig opt p q needed) {l : Label} {t : Nat}
    (jump : X.oc = .jump (.label l)) (stop : X.rc = none)
    (target : opt.target l = some t) (same : X.r.pc = p) : rank opt t < rank opt q := by
  simpa [Check.progress, jump, stop, target, same, Option.all] using X.progress

/-- The state where `follow` stops grows from where its trail ends. -/
theorem Ends.step {c : Code} {o : Side} {oc : Ctrl} {t r : Side} {rc : Option Ctrl}
    (e : Ends c o oc t r rc) : Side.Step t r := by
  cases rc with
  | none => obtain ⟨rfl, -⟩ := e; exact .same rfl rfl (Nat.le_refl _) rfl
  | some k => exact step_shape (.inr e)

theorem explore_ok {orig opt : Code} {p q : Nat} {needed : List (Nat × Nat)}
    (h : explore orig opt p q = .ok needed) : Nonempty (Explored orig opt p q needed) := by
  simp only [explore] at h
  cases ho : runOpt opt (opt.atoms.size + 1) { pc := q } with
  | error e => simp [ho] at h; cases h
  | ok oo =>
    obtain ⟨o, oc⟩ := oo
    simp only [ho, bind, Except.bind] at h
    cases hr : follow orig o oc (orig.atoms.size + 1) { pc := p } with
    | error e => simp only [hr] at h; cases h
    | ok rr =>
      obtain ⟨r, rc⟩ := rr
      simp only [hr] at h
      split at h
      · next eff =>
        split at h
        · next deep =>
          split at h
          · next uses =>
            split at h
            case isFalse => cases h
            rename_i prog
            obtain ⟨to, path, last⟩ := runOpt_path ho
            obtain ⟨tr, trail, ends⟩ := follow_trail hr
            have io : Side.Inv o :=
              (step_shape (.inr last)).inv ((Path.grows path).2 (Side.Inv.fresh q))
            have ir : Side.Inv r := ends.step.inv ((Trail.grows trail).2 (Side.Inv.fresh p))
            simp only [beq_iff_eq] at eff
            simp only [Bool.and_eq_true, decide_eq_true_eq] at deep
            refine ⟨⟨o, oc, r, rc, to, tr, path, last, trail, ends, eff, ?_, ?_, prog, h⟩⟩
            · intro k le
              by_cases lt : k < o.effects.size
              · have ho' : k < o.needs.size := by rw [io.needs]; exact lt
                have hr' : k < r.needs.size := by rw [ir.needs, eff]; exact lt
                rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
                  Array.getElem?_eq_getElem ho', Array.getElem?_eq_getElem hr']
                exact zip_le deep.1 ho' hr'
              · have ho' : ¬ k < o.needs.size := by rw [io.needs]; exact lt
                have hr' : ¬ k < r.needs.size := by rw [ir.needs, eff]; exact lt
                rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
                  Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
                exact deep.2
            · intro j k mem
              have := List.all_eq_true.mp uses (j, k) mem
              simp only at this
              cases hk : r.uses.lookup j with
              | none => rw [hk] at this; cases this
              | some k' =>
                rw [hk] at this
                exact ⟨k', by simpa [Option.any] using this, lookup_mem hk⟩
          · cases h
        · cases h
      · cases h

end Omegyu.Compile.Assembly.Check
