import Omegyu.Compile.Assembly.Law.Run
import Omegyu.Compile.Assembly.Law.Finish

/-!
# Both programs at once

Frames of the two programs are related at a pair (`Related`) when the pair
is found, they run in the same scene for the same message, and their stacks
hold the same words and labels whose definitions are paired (`Lab`).

From states that describe them, the same effect on operands that denote
words runs the same on both (`effect_claim`), and halts `finish` accepts end
the same (`halt_same`).

Mutations, each made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `haltForm` takes a `RETURN` of one byte for a `STOP` | `stop_form` |
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Label Scene Limits Outcome World Message stop_plan return_empty)
open Omegyu.Evm.Asm (Val Frame Program)

/-- Labels whose definitions the pairs found pair. -/
def Lab (orig opt : Code) (found : Pairs) (l l' : Label) : Prop :=
  ∃ t t', orig.target l = some t ∧ opt.target l' = some t' ∧ found.has t t' = true

/-- Frames of the original and the optimised code at a pair found. -/
structure Related (orig opt : Code) (found : Pairs) (f g : Frame) : Prop where
  pair : found.has f.pc g.pc = true
  scene : f.toScene = g.toScene
  msg : f.msg = g.msg
  block : f.block = g.block
  stack : Twin (ValRel (Lab orig opt found)) f.stack g.stack

/-- What the proof reads of the two programs and the pairs found. -/
structure Setting (orig opt : Code) (P Q : Program) (found : Pairs) : Prop where
  rdP : Reads orig P
  rdQ : Reads opt Q
  codeEnd : P.codeEnd = Q.codeEnd
  closed : closed orig opt found = true

/-- Operands that denote words in related starts denote the same words. -/
theorem words_eq {R : Label → Label → Prop} {E E' : Env} (rel : Env.Rel R E E') :
    ∀ {args : List Sym} {W W' : List U256},
      args.map (Sym.eval E) = W.map (fun w => some (.word w)) →
      args.map (Sym.eval E') = W'.map (fun w => some (.word w)) → W = W'
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | x :: a, w :: W, w' :: W', h, h' => by
    simp only [List.map_cons, List.cons.injEq] at h h'
    have nl : ∀ l, x ≠ .label l := by
      rintro l rfl
      simp [Sym.eval] at h
    have v := eval_rel rel nl h.1 h'.1
    simp only [ValRel] at v
    rw [v, words_eq rel h.2 h'.2]

/-- The same effect on the same words, from states that describe frames in
the same scene for the same message, runs the same on both. -/
theorem effect_claim {Q P : Program} {depth : Nat} {start : World} {n : Horizon}
    {R : Label → Label → Prop} {E E' : Env} (rel : Env.Rel R E E') {o : Op} {args : List Sym}
    {s₀ s₀' : Side} {W W' : List U256} {rest rest' : List Val} {fa gb : Frame}
    (m : Model E s₀ { fa with stack := rest }) (m' : Model E' s₀' { gb with stack := rest' })
    (st : fa.stack = W.map .word ++ rest) (st' : gb.stack = W'.map .word ++ rest')
    (ev : args.map (Sym.eval E) = W.map (fun w => some (.word w)))
    (ev' : args.map (Sym.eval E') = W'.map (fun w => some (.word w)))
    (len : W.length = o.takes) (le : (stackEffect o).2 ≤ 1)
    (hp : Evm.Asm.step .unbounded P fa = fa.operate .unbounded o)
    (hq : Evm.Asm.step .unbounded Q gb = gb.operate .unbounded o)
    (scene : fa.toScene = gb.toScene) (msg : fa.msg = gb.msg) (block : fa.block = gb.block)
    (cont : ∀ (v : U256) (fa' gb' : Frame),
      Model { E with results := E.results ++ [v] } (s₀.record o args) fa' →
      Model { E' with results := E'.results ++ [v] } (s₀'.record o args) gb' →
      fa'.toScene = gb'.toScene → fa'.msg = gb'.msg → fa'.block = gb'.block →
      Reach P depth start fa fa' → Simulates Q P depth start n gb' fa') :
    Simulates Q P depth start n.more gb fa := by
  obtain rfl := words_eq rel ev ev'
  have len' := len
  cases hperf : Limits.unbounded.perform (o.plan fa.msg fa.block fa.toScene W) with
  | next leaves sc =>
    have hperf' : Limits.unbounded.perform (o.plan gb.msg gb.block gb.toScene W) =
        .next leaves sc := by rw [← msg, ← block, ← scene, hperf]
    have sp : Evm.Asm.step .unbounded P fa =
        .next { fa with toScene := sc, pc := fa.pc + 1, stack := leaves.map .word ++ rest } := by
      rw [hp, operate_next st len hperf]
    have sq : Evm.Asm.step .unbounded Q gb =
        .next { gb with toScene := sc, pc := gb.pc + 1, stack := leaves.map .word ++ rest' } := by
      rw [hq, operate_next st' len hperf']
    refine sim_next sq (sim_reach (Reach.next sp) ?_)
    exact cont _ _ _ (m.record_next le ev len hperf) (m'.record_next le ev' len hperf')
      rfl msg block (Reach.next sp)
  | halt out =>
    have hperf' : Limits.unbounded.perform (o.plan gb.msg gb.block gb.toScene W) =
        .halt out := by rw [← msg, ← block, ← scene, hperf]
    exact sim_halt (by rw [hq, operate_halt st' len hperf'])
      (by rw [hp, operate_halt st len hperf]) (by rw [← scene])
  | invoke cm cw resume =>
    have hperf' : Limits.unbounded.perform (o.plan gb.msg gb.block gb.toScene W) =
        .invoke cm cw resume := by rw [← msg, ← block, ← scene, hperf]
    have sp := operate_words (f := fa) (o := o) st len
    have sq := operate_words (f := gb) (o := o) st' len
    rw [hperf] at sp
    rw [hperf'] at sq
    refine sim_call (by rw [hq, sq]) (by rw [hp, sp]) block.symm fun out w reach => ?_
    exact cont _ _ _ (m.record_call len hperf out w) (m'.record_call len hperf' out w)
      rfl msg block reach

/-- A halt `haltForm` takes for a `STOP` returns nothing. -/
theorem stop_form {E : Env} {h : Op} {a : List Sym} {W : List U256} {msg : Message}
    {block : Evm.Block} {scene : Scene} {out : Outcome} (form : haltForm h a = (.stop, []))
    (ev : a.map (Sym.eval E) = W.map (fun w => some (.word w))) (len : W.length = h.takes)
    (hout : Limits.unbounded.perform (h.plan msg block scene W) = .halt out) :
    out = .returned .empty := by
  unfold haltForm at form
  split at form
  · next x size =>
    split at form
    · next zero =>
      simp only [beq_iff_eq] at zero
      subst zero
      match W, ev with
      | [wx, w0], ev =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Sym.eval, Option.some.injEq,
          Val.word.injEq] at ev
        obtain ⟨-, rfl, -⟩ := ev
        rw [return_empty] at hout
        cases hout
        rfl
    · cases form
  · cases form
    match W, len with
    | [], _ =>
      rw [stop_plan] at hout
      cases hout
      rfl

theorem form_cases (h : Op) (a : List Sym) :
    haltForm h a = (h, a) ∨ haltForm h a = (.stop, []) := by
  unfold haltForm
  split
  · split
    · exact .inr rfl
    · exact .inl rfl
  · exact .inl rfl

/-- Halts `finish` accepts end the same. -/
theorem halt_same {R : Label → Label → Prop} {E E' : Env} (rel : Env.Rel R E E') {h o' : Op}
    {a a' : List Sym} {W W' : List U256} {msg : Message} {block : Evm.Block} {scene : Scene}
    {out out' : Outcome} (form : haltForm h a = haltForm o' a')
    (ev : a.map (Sym.eval E) = W.map (fun w => some (.word w))) (len : W.length = h.takes)
    (hout : Limits.unbounded.perform (h.plan msg block scene W) = .halt out)
    (ev' : a'.map (Sym.eval E') = W'.map (fun w => some (.word w))) (len' : W'.length = o'.takes)
    (hout' : Limits.unbounded.perform (o'.plan msg block scene W') = .halt out') :
    out = out' := by
  by_cases stop : haltForm h a = (.stop, [])
  · rw [stop_form stop ev len hout, stop_form (form ▸ stop) ev' len' hout']
  · have e₁ := (form_cases h a).resolve_right stop
    have e₂ := (form_cases o' a').resolve_right (form ▸ stop)
    rw [e₁, e₂] at form
    simp only [Prod.mk.injEq] at form
    obtain ⟨rfl, rfl⟩ := form
    obtain rfl := words_eq rel ev ev'
    rw [hout] at hout'
    cases hout'
    rfl

end Omegyu.Compile.Assembly.Check
