import Omegyu.Compile.Assembly.Law.Advance

/-!
# The ends of two stretches, run

Where both stretches end as `finish` accepts, the original, if good, and
the optimised code either end the same or go on to frames related at a
pair that the stretch needs (`close`): a jump to a label of the optimised
code meets the original at the point `follow` found, jumps to the same
value of the start go to labels whose definitions are paired, conditional
jumps on a condition and on it or its negation go the ways the pairs say,
and the same halts end the same.  A jump to a word gets the original stuck,
so a good original never reaches one: there, the claim holds of any end.

A mutation of the checker is rejected where its definitions are stated
(`Law/Finish`) unless that statement is changed to match.  Such pairs,
made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `finish` pairs branch targets without the polarity, `Finished` to match | `close` |
| `finish` accepts jumps to the same value of any kind, `Finished` to match | `close` |
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Atom Label Scene World)
open Omegyu.Evm.Asm (Val Frame Program)

/-- Labels in the same places of related stacks have paired definitions. -/
theorem Stacks.lab {orig opt : Code} {found : Pairs} {o r : Side} {needed : List (Nat × Nat)}
    (s : Stacks orig opt o r needed) (sub : ∀ pq ∈ needed, found.has pq.1 pq.2 = true) :
    ∃ labels, related r o = some labels ∧
      ∀ l l', (l, l') ∈ labels → Lab orig opt found l l' := by
  obtain ⟨labels, h, each⟩ := s
  refine ⟨labels, h, fun l l' m => ?_⟩
  obtain ⟨p, q, hp, hq, mem⟩ := each l l' m
  exact ⟨p, q, hp, hq, sub _ mem⟩

/-- Both programs step to frames related at a pair found, their stacks
described at the two ends. -/
theorem claim_pair {orig opt : Code} {P Q : Program} {found : Pairs} {depth : Nat}
    {start : World} {E E' : Env} (rel : Env.Rel (Lab orig opt found) E E') {o r : Side}
    {labels : List (Label × Label)} (hl : related r o = some labels)
    (lab : ∀ l l', (l, l') ∈ labels → Lab orig opt found l l') {fa gb : Frame}
    {rest rest' : List Val} {p q : Nat} (sr : Stack E r rest) (so : Stack E' o rest')
    (hp : Evm.Asm.step .unbounded P fa = .next { fa with pc := p, stack := rest })
    (hq : Evm.Asm.step .unbounded Q gb = .next { gb with pc := q, stack := rest' })
    (pair : found.has p q = true) (good : Good P depth start fa)
    (scene : fa.toScene = gb.toScene) (msg : fa.msg = gb.msg) (block : fa.block = gb.block)
    {n : Horizon} (ih : ∀ f g, Related orig opt found f g → Good P depth start f →
      Shorter P depth start fa f → Simulates Q P depth start n g f) :
    Simulates Q P depth start n.more gb fa := by
  have reach := Reach.next (depth := depth) (start := start) hp
  exact sim_next hq (sim_reach reach (ih _ _
    ⟨pair, scene, msg, block, related_twin rel sr so hl lab⟩ (good.reach reach) (Shorter.next hp)))

/-- A jump of a good frame goes to a label the program defines. -/
theorem jump_label {P : Program} {depth : Nat} {start : World} {fa : Frame} {v : Val}
    {rest : List Val} (good : Good P depth start fa)
    (h : Evm.Asm.step .unbounded P fa = fa.jump P v rest) :
    ∃ l p, v = .label l ∧ P.target l = some p ∧
      Evm.Asm.step .unbounded P fa = .next { fa with pc := p, stack := rest } := by
  cases v with
  | word w => exact absurd (.inl (by rw [h]; rfl)) good.not_bad
  | label l =>
    cases ht : P.target l with
    | none => exact absurd (.inl (by rw [h]; simp [Frame.jump, ht])) good.not_bad
    | some p => exact ⟨l, p, rfl, ht, by rw [h]; simp [Frame.jump, ht]⟩

/-- A jump to a label the program defines. -/
theorem jump_to {Q : Program} {opt : Code} (rd : Reads opt Q) (E : Env) (gb : Frame)
    {l : Label} {q : Nat} (rest : List Val) (ht : opt.target l = some q) :
    gb.jump Q (Sym.value E (.label l)) rest = .next { gb with pc := q, stack := rest } := by
  simp [Sym.value, Sym.eval, Frame.jump, ← rd.target, ht]

/-- What a conditional jump decides, from how its condition denotes a word. -/
theorem branch_ways {E E' : Env} {R : Label → Label → Prop} (rel : Env.Rel R E E')
    {c c' : Sym} {w w' : U256} (same : (truth c).2 = (truth c').2)
    (hc : Sym.eval E c = some (.word w)) (hc' : Sym.eval E' c' = some (.word w')) :
    (w = 0 ↔ w' = 0) = ((truth c).1 = (truth c').1) := by
  obtain ⟨u, hu, zu⟩ := truth_eval hc
  obtain ⟨u', hu', zu'⟩ := truth_eval hc'
  rw [← same] at hu'
  have nl : ∀ l, (truth c).2 ≠ .label l := by
    intro l e
    rw [e] at hu
    simp [Sym.eval] at hu
  have v := eval_rel rel nl hu hu'
  simp only [ValRel] at v
  subst v
  apply propext
  cases h₁ : (truth c).1 <;> cases h₂ : (truth c').1 <;> rw [h₁] at zu <;> rw [h₂] at zu' <;>
    cases hz : (u == 0) <;> rw [hz] at zu zu' <;> simp at zu zu' <;> simp [zu, zu']

/-- At a successor pair, either the original took a step or the
optimised program spent one of finitely many unmatched jumps. -/
def Descends (P : Program) (depth : Nat) (start : World) (opt : Code)
    (f₀ g₀ f g : Frame) : Prop :=
  Shorter P depth start f₀ f ∨ (f₀ = f ∧ rank opt g.pc < rank opt g₀.pc)

/-- At the ends of both stretches, as `finish` accepts them, the claim
follows from the claims at the pairs found. -/
theorem close {orig opt : Code} {P Q : Program} {found : Pairs} {depth : Nat} {start : World}
    (S : Setting orig opt P Q found) {needed : List (Nat × Nat)}
    (sub : ∀ pq ∈ needed, found.has pq.1 pq.2 = true) {o r t : Side} {oc : Ctrl}
    {rc : Option Ctrl} (fin : Finished orig opt o r needed oc rc)
    (ends : Ends orig o oc t r rc) {E E' : Env} (rel : Env.Rel (Lab orig opt found) E E')
    {fa gb : Frame} (m : Model E t fa) (good : Good P depth start fa)
    (stop : Stop E' Q o gb oc) (scene : fa.toScene = gb.toScene) (msg : fa.msg = gb.msg)
    (block : fa.block = gb.block) {n : Horizon}
    {f₀ g₀ : Frame} (pre : Reach P depth start f₀ fa)
    (progress : ∀ l q', oc = .jump (.label l) → rc = none → opt.target l = some q' →
      r.pc = f₀.pc → rank opt q' < rank opt g₀.pc)
    (ih : ∀ f g, Related orig opt found f g → Good P depth start f →
      Descends P depth start opt f₀ g₀ f g → Simulates Q P depth start n g f) :
    Simulates Q P depth start n.more gb fa := by
  have stepped := fun f g rel good' short =>
    ih f g rel good' (.inl (pre.thenShorter short))
  cases fin with
  | @label l' q' hq' mem stacks =>
    obtain ⟨rfl, -, -, -⟩ := ends
    obtain ⟨labels, hl, lab⟩ := stacks.lab sub
    cases stop with
    | jump _ rest' _ mo machine =>
      rw [jump_to S.rdQ E' gb rest' hq'] at machine
      refine sim_next machine (ih _ _ ⟨?_, scene, msg, block, ?_⟩ good ?_)
      · rw [m.pc]
        exact sub _ mem
      · exact related_twin rel m.stack mo.stack hl lab
      · rcases pre.2 with same | less
        · exact .inr ⟨same, progress _ _ rfl rfl hq' (m.pc.symm.trans (congrArg _ same.symm))⟩
        · exact .inl less
  | slot i stacks =>
    obtain ⟨labels, hl, lab⟩ := stacks.lab sub
    have fits : Fits E r := Classical.byContradiction fun bad =>
      good.not_bad ((step_ctrl_spec m S.rdP ends).2 bad)
    cases (step_ctrl_spec m S.rdP ends).1 fits with
    | jump _ rest dv mr mp =>
      cases stop with
      | jump _ rest' dv' mo mq =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp dv
        obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp dv'
        have vr := eval_rel rel (fun l e => by cases e) hv hv'
        rw [Sym.value_of hv] at mp
        rw [Sym.value_of hv'] at mq
        obtain ⟨l, p, rfl, hpt, hp⟩ := jump_label good mp
        cases v' with
        | word _ => exact (vr : False).elim
        | label l' =>
          obtain ⟨t₁, t₁', ht, ht', has⟩ := vr
          rw [← S.rdP.target, ht] at hpt
          cases hpt
          have hq := jump_to S.rdQ E' gb rest' ht'
          simp only [Sym.value, Sym.eval, Option.getD_some] at hq
          rw [hq] at mq
          exact claim_pair rel hl lab mr.stack mo.stack hp mq has good scene msg block stepped
  | @word t hw _ =>
    have fits : Fits E r := Classical.byContradiction fun bad =>
      good.not_bad ((step_ctrl_spec m S.rdP ends).2 bad)
    cases (step_ctrl_spec m S.rdP ends).1 fits with
    | jump _ rest dv _ mp =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp dv
      obtain ⟨w, rfl⟩ := Sym.eval_isWord hw hv
      rw [Sym.value_of hv] at mp
      obtain ⟨l, p, e, -, -⟩ := jump_label good mp
      cases e
  | @branch l l' c c' tt tt' same ht ht' pol stacks =>
    obtain ⟨labels, hl, lab⟩ := stacks.lab sub
    have fits : Fits E r := Classical.byContradiction fun bad =>
      good.not_bad ((step_ctrl_spec m S.rdP ends).2 bad)
    cases (step_ctrl_spec m S.rdP ends).1 fits with
    | branch _ _ w rest _ hc mr mp =>
      cases stop with
      | branch _ _ w' rest' _ hc' mo mq =>
        have ways := branch_ways rel same hc hc'
        have rpc : fa.pc = r.pc := mr.pc
        have opc : gb.pc = o.pc := mo.pc
        rw [jump_to S.rdP E fa rest ht] at mp
        rw [jump_to S.rdQ E' gb rest' ht'] at mq
        have go := fun {p q : Nat} (hp : Evm.Asm.step .unbounded P fa =
            .next { fa with pc := p, stack := rest })
          (hq : Evm.Asm.step .unbounded Q gb = .next { gb with pc := q, stack := rest' })
          (pair : (p, q) ∈ needed) =>
          claim_pair rel hl lab mr.stack mo.stack hp hq (sub _ pair) good scene msg block stepped
        split at pol
        · next n =>
          have iff : w = 0 ↔ w' = 0 := by rw [ways]; exact n
          split at mp <;> split at mq
          · exact go mp mq (by rw [rpc, opc]; exact pol.2)
          · next z z' => exact absurd (iff.mp z) z'
          · next z z' => exact absurd (iff.mpr z') z
          · exact go mp mq pol.1
        · next n =>
          have iff : ¬ (w = 0 ↔ w' = 0) := by rw [ways]; exact n
          split at mp <;> split at mq
          · next z z' => exact absurd ⟨fun _ => z', fun _ => z⟩ iff
          · exact go mp mq (by rw [rpc]; exact pol.2)
          · exact go mp mq (by rw [opc]; exact pol.1)
          · next z z' =>
            exact absurd ⟨fun e => absurd e z, fun e => absurd e z'⟩ iff
  | @halt o' h a' a form =>
    have fits : Fits E r := Classical.byContradiction fun bad =>
      good.not_bad ((step_ctrl_spec m S.rdP ends).2 bad)
    cases (step_ctrl_spec m S.rdP ends).1 fits with
    | halt _ _ W out ev len hout mp =>
      cases stop with
      | halt _ _ W' out' ev' len' hout' mq =>
        rw [← msg, ← block, ← scene] at hout'
        obtain rfl := halt_same rel form ev len hout ev' len' hout'
        exact sim_halt mq mp (by rw [← scene])

end Omegyu.Compile.Assembly.Check
