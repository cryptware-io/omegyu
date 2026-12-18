import Omegyu.Compile.Assembly.Law.Joint

/-!
# The original runs ahead

Between two effects, the original runs ahead of the optimised code: a good
frame runs its trail's steps that make no effect, each as the walk says,
to the point where the trail makes its next effect or ends (`advance`,
`Ready`).  There, what the original read and used of its start bounds what
the optimised code may read and use until the same effect (`Cert`): the
optimised code's walk reads no deeper and uses no other value as a word
(`opt_fits`), so where the original does not fail or get stuck, neither
does it.

A mutation of the checker is rejected where its definitions are stated
(`Law/Explore`) unless that statement is changed to match.  Such a pair,
made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `follow` falls through a branch on any literal, `Trail.fall` to match | `advance` |
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Atom Label Scene World)
open Omegyu.Evm.Asm (Val Frame Program)

/-- The original, ready for the optimised code's next stretch of steps: its
trail goes on with its next effect, or has ended. -/
def Ready (c : Code) (o a t : Side) : Prop :=
  a = t ∨ ∃ a', step c.atoms a = .next a' ∧ a.effects.size < a'.effects.size ∧
    o.effects[a.effects.size]? = a'.effects.back? ∧ Trail c o a' t

/-- A good frame of the original runs its trail to the next effect or the
end. -/
theorem advance {orig : Code} {P : Program} {depth : Nat} {start : World} {E : Env}
    {o t : Side} (rd : Reads orig P) (ce : P.codeEnd = E.codeEnd) :
    ∀ {a : Side}, Trail orig o a t → ∀ {fa : Frame}, Model E a fa →
      Good P depth start fa → Side.Inv a →
      ∃ a' fa', Reach P depth start fa fa' ∧ Model E a' fa' ∧ fa'.toScene = fa.toScene ∧
        fa'.msg = fa.msg ∧ fa'.block = fa.block ∧ a'.effects = a.effects ∧ Side.Inv a' ∧
        Ready orig o a' t := by
  intro a tr
  induction tr with
  | refl a =>
    intro fa m _ inv
    exact ⟨a, fa, .refl _ _ _ _, m, rfl, rfl, rfl, rfl, inv, .inl rfl⟩
  | next hs check rest ih =>
    next a a₁ t =>
    intro fa m good inv
    have st := step_shape_next hs
    by_cases grew : a.effects.size < a₁.effects.size
    · exact ⟨a, fa, .refl _ _ _ _, m, rfl, rfl, rfl, rfl, inv,
        .inr ⟨a₁, hs, grew, check grew, rest⟩⟩
    have spec := step_next_spec m rd ce hs
    have fits : Fits E a₁ := Classical.byContradiction fun bad => good.not_bad (spec.2 bad)
    cases spec.1 fits with
    | pure fa₁ hstep m₁ scene msg block eff =>
      have reach := Reach.next (depth := depth) (start := start) hstep
      obtain ⟨a', fa', r', m', sc', msg', blk', eff', inv', ready⟩ :=
        ih m₁ (good.reach reach) (st.inv inv)
      exact ⟨a', fa', reach.trans r', m', sc'.trans scene, msg'.trans msg, blk'.trans block,
        eff'.trans eff, inv', ready⟩
    | effect op args s₀ W rest' e eff =>
      exfalso
      apply grew
      rw [e, (Side.record_fields s₀ op args).2.2.2.1, eff]
      simp
  | @jump a a₁ t l p hs ht rest ih =>
    intro fa m good inv
    have spec := step_ctrl_spec m rd hs
    have fits : Fits E a₁ := Classical.byContradiction fun bad => good.not_bad (spec.2 bad)
    cases spec.1 fits with
    | jump _ rest' _ m₁ machine =>
      have hstep : Evm.Asm.step .unbounded P fa = .next { fa with pc := p, stack := rest' } := by
        rw [machine]
        simp [Sym.value, Sym.eval, Frame.jump, ← rd.target, ht]
      have reach := Reach.next (depth := depth) (start := start) hstep
      have m' : Model E { a₁ with pc := p } { fa with pc := p, stack := rest' } :=
        m₁.of rfl (m₁.stack.congr rfl rfl) (m₁.fits.congr rfl rfl) rfl rfl
      obtain ⟨a', fa', r', m'', sc', msg', blk', eff', inv', ready⟩ :=
        ih m' (good.reach reach) (((step_shape (.inr hs)).jump p).inv inv)
      exact ⟨a', fa', reach.trans r', m'', sc', msg', blk',
        eff'.trans (step_shape_ctrl hs).1, inv', ready⟩
  | @fall a a₁ t l hs rest ih =>
    intro fa m good inv
    have spec := step_ctrl_spec m rd hs
    have fits : Fits E a₁ := Classical.byContradiction fun bad => good.not_bad (spec.2 bad)
    cases spec.1 fits with
    | branch _ _ w rest' _ hc m₁ machine =>
      simp only [Sym.eval, Option.some.injEq, Val.word.injEq] at hc
      subst hc
      have hstep : Evm.Asm.step .unbounded P fa =
          .next { fa with pc := fa.pc + 1, stack := rest' } := by
        rw [machine]
        simp
      have reach := Reach.next (depth := depth) (start := start) hstep
      have fpc : fa.pc = a₁.pc := m₁.pc
      have m' : Model E a₁.next { fa with pc := fa.pc + 1, stack := rest' } :=
        m₁.of (by simp [Side.next, fpc]) (m₁.stack.congr rfl rfl) (m₁.fits.congr rfl rfl) rfl rfl
      obtain ⟨a', fa', r', m'', sc', msg', blk', eff', inv', ready⟩ :=
        ih m' (good.reach reach) ((step_shape (.inr hs)).next'.inv inv)
      exact ⟨a', fa', reach.trans r', m'', sc', msg', blk',
        eff'.trans (step_shape_ctrl hs).1, inv', ready⟩
  | @take a a₁ t l w p hs nz ht rest ih =>
    intro fa m good inv
    have spec := step_ctrl_spec m rd hs
    have fits : Fits E a₁ := Classical.byContradiction fun bad => good.not_bad (spec.2 bad)
    cases spec.1 fits with
    | branch _ _ w' rest' _ hc m₁ machine =>
      simp only [Sym.eval, Option.some.injEq, Val.word.injEq] at hc
      subst hc
      have hstep : Evm.Asm.step .unbounded P fa = .next { fa with pc := p, stack := rest' } := by
        rw [machine]
        split
        · next z => exact absurd z nz
        · simp [Sym.value, Sym.eval, Frame.jump, ← rd.target, ht]
      have reach := Reach.next (depth := depth) (start := start) hstep
      have m' : Model E { a₁ with pc := p } { fa with pc := p, stack := rest' } :=
        m₁.of rfl (m₁.stack.congr rfl rfl) (m₁.fits.congr rfl rfl) rfl rfl
      obtain ⟨a', fa', r', m'', sc', msg', blk', eff', inv', ready⟩ :=
        ih m' (good.reach reach) (((step_shape (.inr hs)).jump p).inv inv)
      exact ⟨a', fa', reach.trans r', m'', sc', msg', blk',
        eff'.trans (step_shape_ctrl hs).1, inv', ready⟩

/-- What the original certifies for the optimised code's steps before its
effect `k`, or before its end: how deep it reads the start, and that the
values it used as words by then are words. -/
def Cert (entry : List Val) (r : Side) (k : Nat) : Prop :=
  r.needs.getD k r.base ≤ entry.length ∧
    ∀ j c, (j, c) ∈ r.uses → c ≤ k → ∃ w, entry[j]? = some (.word w)

/-- The certificate where the original's trail goes on with an effect. -/
theorem cert_effect {orig : Code} {P : Program} {depth : Nat} {start : World} {E : Env}
    {o a a' t r : Side} {oc : Ctrl} {rc : Option Ctrl} {fa : Frame} (rd : Reads orig P)
    (ce : P.codeEnd = E.codeEnd) (m : Model E a fa) (good : Good P depth start fa)
    (inv : Side.Inv a) (hs : step orig.atoms a = .next a')
    (grew : a.effects.size < a'.effects.size) (rest : Trail orig o a' t)
    (ends : Ends orig o oc t r rc) : Cert E.entry r a.effects.size := by
  have fits : Fits E a' :=
    Classical.byContradiction fun bad => good.not_bad ((step_next_spec m rd ce hs).2 bad)
  have st := step_shape_next hs
  obtain ⟨-, ⟨nm, hn⟩, -, ⟨um, hu, uk⟩⟩ := (Trail.grows rest).1.trans ends.step.grows
  rcases st.effects with ⟨e, -⟩ | ⟨x, e, n⟩
  · rw [e] at grew; omega
  have size : a.effects.size < a'.needs.size := by rw [n]; simp [inv.needs]
  have get : r.needs[a.effects.size]? = some a'.base := by
    rw [hn, Array.getElem?_append_left size, n, ← inv.needs]
    simp
  refine ⟨?_, fun j c mem le => ?_⟩
  · rw [Array.getD_eq_getD_getElem?, get]
    exact fits.base
  · rw [hu] at mem
    rcases List.mem_append.mp mem with new | old
    · have := uk _ new
      rw [e] at this
      simp at this
      omega
    · exact fits.words _ old

/-- Where `follow` stops, the effects are those where its trail ends. -/
theorem Ends.same {c : Code} {o : Side} {oc : Ctrl} {t r : Side} {rc : Option Ctrl}
    (e : Ends c o oc t r rc) : r.effects = t.effects := by
  cases rc with
  | none => obtain ⟨rfl, -⟩ := e; rfl
  | some k => exact (step_shape_ctrl e).1

/-- The certificate where the original's trail has ended. -/
theorem cert_end {orig : Code} {P : Program} {depth : Nat} {start : World} {E : Env}
    {o t r : Side} {oc : Ctrl} {rc : Option Ctrl} {fa : Frame} (rd : Reads orig P)
    (m : Model E t fa) (good : Good P depth start fa) (inv : Side.Inv t)
    (ends : Ends orig o oc t r rc) : Cert E.entry r t.effects.size ∧ Fits E r := by
  have fits : Fits E r := by
    cases rc with
    | none => obtain ⟨rfl, -⟩ := ends; exact m.fits
    | some k =>
      exact Classical.byContradiction fun bad => good.not_bad ((step_ctrl_spec m rd ends).2 bad)
  have st := ends.step
  have inv' := st.inv inv
  have same := ends.same
  refine ⟨⟨?_, fun j c mem _ => fits.words _ mem⟩, fits⟩
  rw [Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_none (by rw [inv'.needs, same]; exact Nat.le_refl _)]
  exact fits.base

/-- The optimised code's walk, bounded as the original certifies, fits a
start related to the original's. -/
theorem opt_fits {R : Label → Label → Prop} {E E' : Env} (rel : Env.Rel R E E') {x o r : Side}
    {k : Nat} (cert : Cert E.entry r k) (base : x.base ≤ o.needs.getD k o.base)
    (needs : o.needs.getD k o.base ≤ r.needs.getD k r.base)
    (sub : ∀ u ∈ x.uses, u ∈ o.uses ∧ u.2 ≤ k)
    (uses : ∀ j c, (j, c) ∈ o.uses → ∃ c', c' ≤ c ∧ (j, c') ∈ r.uses) : Fits E' x := by
  refine ⟨?_, fun u mem => ?_⟩
  · rw [← rel.entry.length]
    exact Nat.le_trans base (Nat.le_trans needs cert.1)
  · obtain ⟨inO, le⟩ := sub u mem
    obtain ⟨c', le', inR⟩ := uses u.1 u.2 inO
    obtain ⟨w, hw⟩ := cert.2 u.1 c' inR (Nat.le_trans le' le)
    obtain ⟨v', hv', r'⟩ := rel.entry.getElem? hw
    cases v' with
    | word w' => exact ⟨w', hv'⟩
    | label _ => cases r'

/-- How deep the optimised code reads, and what it uses, after a step that
goes on from a state with `k` effects. -/
theorem opt_bound_next {atoms : Array Atom} {b x t o : Side} {oc : Ctrl}
    (hs : step atoms b = .next x) (path : Path atoms x t) (last : step atoms t = .ctrl o oc)
    (inv : Side.Inv b) :
    x.base ≤ o.needs.getD b.effects.size o.base ∧
      ∀ u ∈ x.uses, u ∈ o.uses ∧ u.2 ≤ b.effects.size := by
  have st := step_shape_next hs
  have inv' := st.inv inv
  obtain ⟨⟨em, he⟩, ⟨nm, hn⟩, pbase, ⟨pm, hp, -⟩⟩ := path.grows.1
  have invT := path.grows.2 inv'
  have lst := step_shape (.inr last)
  obtain ⟨oeff, oneeds⟩ := step_shape_ctrl last
  obtain ⟨-, -, obase, ⟨om, ho, -⟩⟩ := lst.grows
  constructor
  · rcases st.effects with ⟨e, -⟩ | ⟨y, e, n⟩
    · by_cases lt : x.effects.size < t.effects.size
      · have := path.base_le inv' lt
        rw [e] at this lt
        have size : b.effects.size < t.needs.size := by rw [invT.needs]; exact lt
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem size] at this
        rw [oneeds, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem size]
        exact this
      · have size : o.needs.size ≤ b.effects.size := by
          rw [oneeds, invT.needs]
          rw [e] at lt
          omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none size]
        exact Nat.le_trans pbase obase
    · have size : b.effects.size < x.needs.size := by rw [n]; simp [inv.needs]
      have get : o.needs[b.effects.size]? = some x.base := by
        rw [oneeds, hn, Array.getElem?_append_left size, n, ← inv.needs]
        simp
      rw [Array.getD_eq_getD_getElem?, get]
      exact Nat.le_refl _
  · intro u mem
    refine ⟨by rw [ho, hp]; exact List.mem_append_right _ (List.mem_append_right _ mem), ?_⟩
    obtain ⟨-, -, ⟨more, hmore, mk⟩⟩ := st
    rw [hmore] at mem
    rcases List.mem_append.mp mem with new | old
    · exact Nat.le_of_eq (mk u new)
    · exact inv.uses u old

/-- How deep the optimised code reads, and what it uses, at the step that
ends its stretch. -/
theorem opt_bound_ctrl {atoms : Array Atom} {t o : Side} {oc : Ctrl}
    (last : step atoms t = .ctrl o oc) (inv : Side.Inv t) :
    o.base ≤ o.needs.getD t.effects.size o.base ∧
      ∀ u ∈ o.uses, u ∈ o.uses ∧ u.2 ≤ t.effects.size := by
  have st := step_shape (.inr last)
  obtain ⟨oeff, oneeds⟩ := step_shape_ctrl last
  refine ⟨?_, fun u mem => ⟨mem, ?_⟩⟩
  · rw [Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by rw [oneeds, inv.needs]; exact Nat.le_refl _)]
    exact Nat.le_refl _
  · obtain ⟨-, -, ⟨more, hmore, mk⟩⟩ := st
    rw [hmore] at mem
    rcases List.mem_append.mp mem with new | old
    · exact Nat.le_of_eq (mk u new)
    · exact inv.uses u old

end Omegyu.Compile.Assembly.Check
