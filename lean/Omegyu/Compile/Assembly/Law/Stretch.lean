import Omegyu.Compile.Assembly.Law.Close

/-!
# Two stretches, run side by side

Along the optimised code's stretch from a pair, each step either makes no
effect, while the original, if good, runs ahead to its next effect or its
end, or makes the effect the original makes next, on the same words, from
the same scene (`stretch`).  The optimised code reads and uses no more of
the start than the original has by then, so it neither gets stuck nor
fails for a short stack, and at the end of both stretches `close` applies.

A mutation of the checker is rejected where its definitions are stated
(`Law/Explore`) unless that statement is changed to match.  Such a pair,
made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `explore` accepts a use one effect later, `Explored.uses` to match | `stretch` |
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Atom Label Scene World)
open Omegyu.Evm.Asm (Val Frame Program)

theorem Env.Rel.extend {R : Label → Label → Prop} {E E' : Env} (rel : Env.Rel R E E')
    (v : U256) :
    Env.Rel R { E with results := E.results ++ [v] } { E' with results := E'.results ++ [v] } :=
  ⟨rel.entry, by simp only; rw [rel.results], rel.codeEnd⟩

/-- The effect a step of the optimised code records is the one at its place
where the stretch ends. -/
theorem effect_at {atoms : Array Atom} {b x t o s₀ : Side} {oc : Ctrl} {op : Op}
    {args : List Sym} (hx : x = s₀.record op args) (e₀ : s₀.effects = b.effects)
    (rest : Path atoms x t) (last : step atoms t = .ctrl o oc) :
    o.effects[b.effects.size]? = some ⟨op, args⟩ := by
  obtain ⟨⟨em, he⟩, -, -, -⟩ := rest.grows.1
  have xe : x.effects = b.effects.push ⟨op, args⟩ := by
    rw [hx, (Side.record_fields s₀ op args).2.2.2.1, e₀]
  rw [(step_shape_ctrl last).1, he, xe, Array.getElem?_append_left (by simp)]
  simp

/-- The optimised code's stretch from states that describe related frames,
the original's trail on the way to the same end: the original, if good,
answers for the optimised code. -/
theorem stretch {orig opt : Code} {P Q : Program} {found : Pairs} {depth : Nat}
    {start : World} (S : Setting orig opt P Q found) {needed : List (Nat × Nat)}
    (sub : ∀ pq ∈ needed, found.has pq.1 pq.2 = true) {o r t tr : Side} {oc : Ctrl}
    {rc : Option Ctrl} (fin : Finished orig opt o r needed oc rc)
    (last : step opt.atoms t = .ctrl o oc) (ends : Ends orig o oc tr r rc)
    (effects : r.effects.size = o.effects.size)
    (needs : ∀ k, k ≤ o.effects.size → o.needs.getD k o.base ≤ r.needs.getD k r.base)
    (uses : ∀ j k, (j, k) ∈ o.uses → ∃ k', k' ≤ k ∧ (j, k') ∈ r.uses)
    {N : Horizon} {f₀ g₀ : Frame}
    (progress : ∀ l q', oc = .jump (.label l) → rc = none → opt.target l = some q' →
      r.pc = f₀.pc → rank opt q' < rank opt g₀.pc)
    (ih : ∀ n : Horizon, n.more.Within N → ∀ f g, Related orig opt found f g →
      Good P depth start f → Descends P depth start opt f₀ g₀ f g →
      Simulates Q P depth start n g f) :
    ∀ {b : Side}, Path opt.atoms b t → ∀ {a : Side} {E E' : Env} {fa gb : Frame} {n : Horizon},
      n.Within N → Env.Rel (Lab orig opt found) E E' → P.codeEnd = E.codeEnd →
      Model E a fa → Model E' b gb → Trail orig o a tr → Good P depth start fa →
      Side.Inv a → Side.Inv b → a.effects.size = b.effects.size →
      fa.toScene = gb.toScene → fa.msg = gb.msg → fa.block = gb.block →
      Reach P depth start f₀ fa → Simulates Q P depth start n gb fa := by
  have rsame := ends.same
  intro b path
  induction path with
  | refl b =>
    intro a E E' fa gb n le rel ce ma mb trail good ia ib size scene msg block pre
    rcases n.cases' with rfl | ⟨n, rfl⟩
    · exact claim_zero _ _ _ _ _ _
    · obtain ⟨a', fa', reach, ma', sc', msg', blk', eff', ia', ready⟩ :=
        advance S.rdP ce trail ma good ia
      have good' := good.reach reach
      have oeff := (step_shape_ctrl last).1
      have k_eq : a'.effects.size = b.effects.size := by rw [eff', size]
      rcases ready with rfl | ⟨a'', hs, grew, -, rest⟩
      · obtain ⟨cert, -⟩ := cert_end S.rdP ma' good' ia' ends
        rw [k_eq] at cert
        have bound := opt_bound_ctrl last ib
        have fits : Fits E' o :=
          opt_fits rel cert bound.1 (needs _ (by rw [oeff]; exact Nat.le_refl _)) bound.2 uses
        have stop := (step_ctrl_spec mb S.rdQ last).1 fits
        exact sim_reach reach (close S sub fin ends rel ma' good' stop (sc'.trans scene)
          (msg'.trans msg) (blk'.trans block) (pre.trans reach) progress (ih n le))
      · exfalso
        obtain ⟨⟨em, he⟩, -, -, -⟩ := (Trail.grows rest).1
        have h₁ : tr.effects.size = a''.effects.size + em.size := by rw [he, Array.size_append]
        have h₂ : r.effects.size = tr.effects.size := by rw [rsame]
        have h₃ : o.effects.size = b.effects.size := by rw [oeff]
        omega
  | @cons b x t hs rest ihp =>
    intro a E E' fa gb n le rel ce ma mb trail good ia ib size scene msg block pre
    rcases n.cases' with rfl | ⟨n, rfl⟩
    · exact claim_zero _ _ _ _ _ _
    · obtain ⟨a', fa', reach, ma', sc', msg', blk', eff', ia', ready⟩ :=
        advance S.rdP ce trail ma good ia
      have good' := good.reach reach
      have k_eq : a'.effects.size = b.effects.size := by rw [eff', size]
      have ce' : Q.codeEnd = E'.codeEnd := by rw [← S.codeEnd, ce, rel.codeEnd]
      have oeff := (step_shape_ctrl last).1
      obtain ⟨⟨em, he⟩, -, -, -⟩ := rest.grows.1
      obtain ⟨⟨em₀, he₀⟩, -, -, -⟩ := (step_shape_next hs).grows
      have h₁ : t.effects.size = x.effects.size + em.size := by rw [he, Array.size_append]
      have h₂ : x.effects.size = b.effects.size + em₀.size := by rw [he₀, Array.size_append]
      have h₃ : o.effects.size = t.effects.size := by rw [oeff]
      have h₄ : r.effects.size = tr.effects.size := by rw [rsame]
      have cert : Cert E.entry r b.effects.size := by
        rcases ready with rfl | ⟨a'', hs', grew, -, rest'⟩
        · rw [← k_eq]
          exact (cert_end S.rdP ma' good' ia' ends).1
        · rw [← k_eq]
          exact cert_effect S.rdP ce ma' good' ia' hs' grew rest' ends
      have ix := (step_shape_next hs).inv ib
      have bound := opt_bound_next hs rest last ib
      have fits : Fits E' x := opt_fits rel cert bound.1 (needs _ (by omega)) bound.2 uses
      cases (step_next_spec mb S.rdQ ce' hs).1 fits with
      | pure gb' hq mx sc mg bk eff =>
        have trail' : Trail orig o a' tr := by
          rcases ready with rfl | ⟨a'', hs', -, check, rest'⟩
          · exact .refl _
          · exact .next hs' (fun _ => check) rest'
        exact sim_next hq (sim_reach reach (ihp last (Horizon.lower le) rel ce ma' mx trail'
          good' ia' ix (by rw [k_eq, eff]) (sc'.trans (scene.trans sc.symm))
          (msg'.trans (msg.trans mg.symm)) (blk'.trans (block.trans bk.symm)) (pre.trans reach)))
      | effect op args s₀ W rst hx e₀ n₀ m₀ st ev len le₁ hq =>
        have xs : x.effects.size = b.effects.size + 1 := by
          rw [hx, (Side.record_fields s₀ op args).2.2.2.1, Array.size_push, e₀]
        rcases ready with rfl | ⟨a'', hs', grew, check, rest'⟩
        · exfalso
          omega
        have spec := step_next_spec ma' S.rdP ce hs'
        have fitsR : Fits E a'' :=
          Classical.byContradiction fun bad => good'.not_bad (spec.2 bad)
        cases spec.1 fitsR with
        | pure _ _ _ _ _ _ eff =>
          rw [eff] at grew
          exact absurd grew (Nat.lt_irrefl _)
        | effect op' args' s₀' W' rst' ha e₀' n₀' m₀' st' ev' len' le' hp =>
          have back : a''.effects.back? = some ⟨op', args'⟩ := by
            rw [ha, (Side.record_fields s₀' op' args').2.2.2.1]
            simp
          rw [k_eq, effect_at hx e₀ rest last, back] at check
          simp only [Option.some.injEq, Effect.mk.injEq] at check
          obtain ⟨rfl, rfl⟩ := check
          have as : a''.effects.size = x.effects.size := by
            rw [ha, (Side.record_fields s₀' op args).2.2.2.1, Array.size_push, e₀', xs, k_eq]
          have ia'' := (step_shape_next hs').inv ia'
          refine sim_reach reach (effect_claim rel m₀' m₀ st' st ev' ev len' le' hp hq
            (sc'.trans scene) (msg'.trans msg) (blk'.trans block) ?_)
          intro v fa'' gb'' mr mo sc'' mg'' bk'' reach'
          rw [← ha] at mr
          rw [← hx] at mo
          exact ihp last (Horizon.lower le) (rel.extend v) ce mr mo rest' (good'.reach reach') ia''
            ix as sc'' mg'' bk'' ((pre.trans reach).trans reach')

end Omegyu.Compile.Assembly.Check
