import Omegyu.Compile.Assembly.Law.Stop
import Omegyu.Compile.Assembly.Law.Explore

/-!
# The ends of two stretches

`finish` accepts two ends only as one of five cases (`Finished`): a jump to
a label where the original stopped, jumps to the same value of the start,
jumps to the same word, conditional jumps on the same condition or its
negation with the targets paired by polarity, or the same halt.  For every
case but a halt, the
stacks are related, and the definitions of each pair of labels in the same
places are needed (`Stacks`).  Related stacks describe stacks related value
by value (`related_twin`).

Mutations, each made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `finish` pairs the branch targets without looking at the polarity | `finish_ok` |
| `pairUp` relates any two values that are not both labels | `pairUp_twin` |
| `related` reads the stacks down to the shallower depth | `related_twin` |
| `finish` does not compare the targets of jumps to words | `finish_ok` [^1] |

[^1]: only here: no good original reaches a jump to a word, so `close` holds
of any end there.  The comparison keeps what the check accepts right on the
machine, where both programs jump through the same word.
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Atom Label)
open Omegyu.Evm.Asm (Val)

/-- Related stacks at two ends, each pair of labels in the same places
having its definitions needed. -/
def Stacks (orig opt : Code) (o r : Side) (needed : List (Nat × Nat)) : Prop :=
  ∃ labels, related r o = some labels ∧ ∀ l l', (l, l') ∈ labels →
    ∃ p q, orig.target l = some p ∧ opt.target l' = some q ∧ (p, q) ∈ needed

theorem Stacks.mono {orig opt : Code} {o r : Side} {ps needed : List (Nat × Nat)}
    (s : Stacks orig opt o r ps) (sub : ∀ x ∈ ps, x ∈ needed) : Stacks orig opt o r needed := by
  obtain ⟨labels, h, each⟩ := s
  refine ⟨labels, h, fun l l' m => ?_⟩
  obtain ⟨p, q, hp, hq, mem⟩ := each l l' m
  exact ⟨p, q, hp, hq, sub _ mem⟩

/-- The ends `finish` accepts. -/
inductive Finished (orig opt : Code) (o r : Side) (needed : List (Nat × Nat)) :
    Ctrl → Option Ctrl → Prop where
  | label {l' : Label} {q' : Nat} : opt.target l' = some q' → (r.pc, q') ∈ needed →
      Stacks orig opt o r needed → Finished orig opt o r needed (.jump (.label l')) none
  | slot (i : Nat) : Stacks orig opt o r needed →
      Finished orig opt o r needed (.jump (.slot i)) (some (.jump (.slot i)))
  | word {t : Sym} : t.isWord = true → Stacks orig opt o r needed →
      Finished orig opt o r needed (.jump t) (some (.jump t))
  | branch {l l' : Label} {c c' : Sym} {t t' : Nat} : (truth c).2 = (truth c').2 →
      orig.target l = some t → opt.target l' = some t' →
      (if (truth c).1 = (truth c').1 then (t, t') ∈ needed ∧ (r.pc + 1, o.pc + 1) ∈ needed
       else (t, o.pc + 1) ∈ needed ∧ (r.pc + 1, t') ∈ needed) →
      Stacks orig opt o r needed →
      Finished orig opt o r needed (.branch (.label l') c') (some (.branch (.label l) c))
  | halt {o' h : Op} {a' a : List Sym} : haltForm h a = haltForm o' a' →
      Finished orig opt o r needed (.halt o' a') (some (.halt h a))

theorem labelPairs_ok {orig opt : Code} {labels : List (Label × Label)}
    {ps : List (Nat × Nat)} (h : labelPairs orig opt labels = .ok ps) :
    ∀ l l', (l, l') ∈ labels →
      ∃ p q, orig.target l = some p ∧ opt.target l' = some q ∧ (p, q) ∈ ps := by
  induction labels generalizing ps with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨l₀, l₀'⟩ := x
    simp only [labelPairs, List.mapM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · next b hb =>
      split at h
      · cases h
      · next bs hbs =>
        cases h
        intro l l' mem
        rcases List.mem_cons.mp mem with e | mem
        · cases e
          split at hb
          · next p q hp hq =>
            cases hb
            exact ⟨p, q, hp, hq, List.mem_cons_self⟩
          · cases hb
        · obtain ⟨p, q, hp, hq, m⟩ := ih hbs l l' mem
          exact ⟨p, q, hp, hq, List.mem_cons_of_mem _ m⟩

theorem stacks_of {orig opt : Code} {o r : Side} {ps : List (Nat × Nat)} {msg : String}
    (h : (match related r o with
      | some labels => labelPairs orig opt labels
      | none => throw msg) = Except.ok ps) : Stacks orig opt o r ps := by
  split at h
  · next labels hl => exact ⟨labels, hl, labelPairs_ok h⟩
  · cases h

theorem finish_ok {orig opt : Code} {o r : Side} {oc : Ctrl} {rc : Option Ctrl}
    {needed : List (Nat × Nat)} (h : finish orig opt o oc r rc = .ok needed) :
    Finished orig opt o r needed oc rc := by
  simp only [finish, bind, Except.bind] at h
  split at h
  · split at h
    · next q' hq =>
      split at h
      · cases h
      · next ps hps =>
        cases h
        exact .label hq List.mem_cons_self
          ((stacks_of hps).mono fun x m => List.mem_cons_of_mem _ m)
    · cases h
  · split at h
    · next i j =>
      split at h
      · next same =>
        simp only [beq_iff_eq] at same
        subst same
        exact .slot i (stacks_of h)
      · cases h
    · split at h
      · next c =>
        simp only [Bool.and_eq_true, beq_iff_eq] at c
        obtain ⟨rfl, w⟩ := c
        exact .word w (stacks_of h)
      · cases h
  · split at h
    · next same =>
      simp only [beq_iff_eq] at same
      split at h
      · next t t' ht ht' =>
        split at h
        · cases h
        · next ps hps =>
          cases h
          refine .branch same ht ht' ?_
            ((stacks_of hps).mono fun x m => List.mem_append_right _ m)
          split
          · next pol =>
            simp [pol]
          · next pol =>
            simp only [beq_iff_eq, pol, ite_false]
            simp
      · cases h
    · cases h
  · split at h
    · next same =>
      simp only [beq_iff_eq] at same
      exact .halt same
    · cases h
  · cases h

/-! ## Related stacks -/

/-- Lists `pairUp` relates denote related values. -/
theorem pairUp_twin {R : Label → Label → Prop} {E E' : Env} (rel : Env.Rel R E E') :
    ∀ {xs ys : List Sym} {labels : List (Label × Label)}, pairUp xs ys = some labels →
      (∀ x ∈ xs, (Sym.eval E x).isSome) → (∀ y ∈ ys, (Sym.eval E' y).isSome) →
      (∀ l l', (l, l') ∈ labels → R l l') →
      Twin (ValRel R) (xs.map (Sym.value E)) (ys.map (Sym.value E'))
  | [], [], _, _, _, _, _ => .nil
  | [], _ :: _, _, h, _, _, _ => by simp [pairUp] at h
  | _ :: _, [], _, h, _, _, _ => by simp [pairUp] at h
  | x :: a, y :: b, labels, h, dx, dy, lab => by
    simp only [pairUp] at h
    split at h
    · next l l' =>
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      refine .cons ?_ (pairUp_twin rel hrest (fun x m => dx x (List.mem_cons_of_mem _ m))
        (fun y m => dy y (List.mem_cons_of_mem _ m))
        (fun l l' m => lab l l' (List.mem_cons_of_mem _ m)))
      simp only [Sym.value, Sym.eval, Option.getD_some, ValRel]
      exact lab l l' List.mem_cons_self
    · next nl =>
      split at h
      · next same =>
        simp only [beq_iff_eq] at same
        subst same
        refine .cons ?_ (pairUp_twin rel h (fun x m => dx x (List.mem_cons_of_mem _ m))
          (fun y m => dy y (List.mem_cons_of_mem _ m)) lab)
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (dx x List.mem_cons_self)
        obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp (dy x List.mem_cons_self)
        rw [Sym.value_of hv, Sym.value_of hv']
        refine eval_rel rel ?_ hv hv'
        rintro l rfl
        exact nl l l rfl rfl
      · cases h

/-- The stack a state describes, read down to a depth of the start. -/
theorem Stack.down {E : Env} {s : Side} {stack : List Val} (st : Stack E s stack) {d : Nat}
    (le : s.base ≤ d) (deep : d ≤ E.entry.length) :
    (∀ x ∈ s.down d, (Sym.eval E x).isSome) ∧
      stack = (s.down d).map (Sym.value E) ++ E.entry.drop d := by
  constructor
  · intro x mem
    rcases List.mem_append.mp mem with top | slots
    · exact st.defined x top
    · obtain ⟨i, range, rfl⟩ := List.mem_map.mp slots
      simp only [List.mem_range'_1] at range
      simp [Sym.eval, List.getElem?_eq_getElem (show i < E.entry.length by omega)]
  · rw [st.eq, drop_range' (k := d - s.base) (by omega), show s.base + (d - s.base) = d by omega]
    simp [Side.down, Sym.value, Sym.eval]

/-- Stacks two related states describe are related value by value. -/
theorem related_twin {R : Label → Label → Prop} {E E' : Env} (rel : Env.Rel R E E') {r o : Side}
    {st st' : List Val} (sr : Stack E r st) (so : Stack E' o st')
    {labels : List (Label × Label)} (h : related r o = some labels)
    (lab : ∀ l l', (l, l') ∈ labels → R l l') : Twin (ValRel R) st st' := by
  have len := rel.entry.length
  have deep : max r.base o.base ≤ E.entry.length := Nat.max_le.mpr ⟨sr.base, len ▸ so.base⟩
  obtain ⟨dr, er⟩ := sr.down (Nat.le_max_left _ _) deep
  obtain ⟨dO, eo⟩ := so.down (Nat.le_max_right _ _) (len ▸ deep)
  rw [er, eo]
  exact (pairUp_twin rel h dr dO lab).append (rel.entry.drop _)

end Omegyu.Compile.Assembly.Check
