import Omegyu.Compile.Assembly.Law.Side
import Omegyu.Compile.Assembly.Law.Machine
import Omegyu.Evm.Law.Machine

/-!
# Frames a walk describes

A state of the walk describes a frame of assembly from a start (`Model`):
the frame's counter is the walk's, its stack the one the walk's values
describe (`Stack`), the start holds what the walk read of it (`Fits`), the
effects so far left their words, and the memory holds the word the last
effect stored, if it stored one.  An effect recorded (`Side.record`) runs on
the words its operands denote, and the frame after its outcome is described
by the state after it with the word it left (`Model.record_next`,
`Model.record_call`).

Mutations, each made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `effect` pushes a result for an effect that leaves no word | `Side.effect_eq` |
| `effect` forwards a load of a word stored at another offset | `Side.effect_eq` |
| `effect` forwards a load of the first word stored, past later effects | `Side.effect_eq` |
| `effect` records the depth `0` for an effect | `Side.effect_eq` |
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Label Scene Limits Memory World Message plan_leaves plan_call mstore_plan
  mload_written)
open Omegyu.Evm.Asm (Val Frame Program)

/-- What a state needs of the start: it read no deeper than the start holds,
and the values of the start it used as words are words. -/
structure Fits (E : Env) (s : Side) : Prop where
  base : s.base ≤ E.entry.length
  words : ∀ u ∈ s.uses, ∃ w, E.entry[u.1]? = some (.word w)

/-- A frame of assembly that a walk's state describes from a start. -/
structure Model (E : Env) (s : Side) (f : Frame) : Prop where
  pc : f.pc = s.pc
  stack : Stack E s f.stack
  fits : Fits E s
  results : E.results.length = s.effects.size
  stored : ∀ b x, s.effects.back? = some ⟨.mstore, [b, x]⟩ →
    ∃ (m : Memory) (wb wx : U256), Sym.eval E b = some (.word wb) ∧
      Sym.eval E x = some (.word wx) ∧ f.memory = m.write wb.toNat wx.toBytes

/-- A state after an effect recorded, not forwarded. -/
def Side.record (s : Side) (o : Op) (args : List Sym) : Side :=
  let k := s.effects.size
  let s := { s with effects := s.effects.push ⟨o, args⟩, needs := s.needs.push s.base }
  (if (stackEffect o).2 = 1 then s.push (.result k) else s).next

theorem Side.effect_eq (s : Side) (o : Op) (args : List Sym) :
    effect s o args = s.record o args ∨
      ∃ a x, o = .mload ∧ args = [a] ∧ s.effects.back? = some ⟨.mstore, [a, x]⟩ ∧
        effect s o args = (s.push x).next := by
  by_cases fw : ∃ a x, o = .mload ∧ args = [a] ∧ s.effects.back? = some ⟨.mstore, [a, x]⟩
  · obtain ⟨a, x, rfl, rfl, back⟩ := fw
    right
    refine ⟨a, x, rfl, rfl, back, ?_⟩
    simp [effect, back]
  · left
    unfold effect
    split
    · next a b x back =>
      have : ¬ (a == b) = true := by
        intro same
        simp only [beq_iff_eq] at same
        subst same
        exact fw ⟨a, x, rfl, rfl, back⟩
      simp only [this, Bool.false_eq_true, ite_false]
      rfl
    · rfl

/-! ## The machine's side -/

theorem advance_unbounded (f : Frame) (scene : Scene) (stack : List Val) :
    f.advance .unbounded scene stack = .next { f with toScene := scene, pc := f.pc + 1, stack } :=
  rfl

theorem Val.words_map (ws : List U256) : Val.words (ws.map .word) = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [Val.words, ih]

theorem Val.words_label {vs : List Val} {l : Label} (mem : .label l ∈ vs) :
    Val.words vs = none := by
  induction vs with
  | nil => cases mem
  | cons v vs ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · rfl
    · cases v with
      | word w => simp [Val.words, ih m]
      | label _ => rfl

/-- An operation on words. -/
theorem operate_words {f : Frame} {o : Op} {W : List U256} {rest : List Val}
    (st : f.stack = W.map .word ++ rest) (len : W.length = o.takes) :
    f.operate .unbounded o =
      match Limits.unbounded.perform (o.plan f.msg f.block f.toScene W) with
      | .next leaves scene =>
        .next { f with toScene := scene, pc := f.pc + 1, stack := leaves.map .word ++ rest }
      | .halt outcome => .halt outcome
      | .invoke msg world resume =>
        .call (o.budget W) msg world fun outcome world =>
          let (word, scene) := resume outcome world
          { f with toScene := scene, pc := f.pc + 1, stack := .word word :: rest } := by
  simp only [Frame.operate, Evm.operands?, st, List.length_append, List.length_map, len,
    Nat.le_add_right, ite_true, List.take_left', List.drop_left', Val.words_map]
  rfl

/-- An operation on a stack too short. -/
theorem operate_short {f : Frame} {o : Op} (h : f.stack.length < o.takes) :
    f.operate .unbounded o = .halt (.failed .stackUnderflow) := by
  simp [Frame.operate, Evm.operands?, show ¬ o.takes ≤ f.stack.length by omega]

/-- An operation on a label. -/
theorem operate_label {f : Frame} {o : Op} {args rest : List Val} {l : Label}
    (st : f.stack = args ++ rest) (len : args.length = o.takes) (mem : .label l ∈ args) :
    f.operate .unbounded o = .stuck := by
  simp only [Frame.operate, Evm.operands?, st, List.length_append, len, Nat.le_add_right,
    ite_true, List.take_left', List.drop_left', Val.words_label mem]

/-! ## The walk's side -/

/-- A value that denotes a label is one, or a value of the start that is. -/
theorem eval_label {E : Env} {x : Sym} {l : Label} (h : Sym.eval E x = some (.label l)) :
    x = .label l ∨ ∃ j, x = .slot j ∧ E.entry[j]? = some (.label l) := by
  cases x with
  | slot j => exact .inr ⟨j, rfl, h⟩
  | label l' => simp [Sym.eval] at h; exact .inl (by rw [h])
  | word _ | codeEnd _ => simp [Sym.eval] at h
  | result _ => simp [Sym.eval] at h
  | un o a => obtain ⟨_, _, _, _, e⟩ := Sym.eval_un.mp h; cases e
  | bin o a b => obtain ⟨_, _, _, _, _, _, e⟩ := Sym.eval_bin.mp h; cases e
  | tern o a b c => obtain ⟨_, _, _, _, _, _, _, _, e⟩ := Sym.eval_tern.mp h; cases e

/-- Operands used as words denote words, when the start holds words where
they are used. -/
theorem args_words {E : Env} {s s' : Side} {args : List Sym} (use : s.useAll args = some s')
    (words : ∀ u ∈ s'.uses, ∃ w, E.entry[u.1]? = some (.word w))
    (defined : ∀ x ∈ args, (Sym.eval E x).isSome) :
    ∃ W : List U256, args.map (Sym.eval E) = W.map (fun w => some (.word w)) ∧
      args.map (Sym.value E) = W.map .word ∧ W.length = args.length := by
  obtain ⟨-, -, -, -, -, -, nl, sl⟩ := Side.useAll_fields use
  clear use
  induction args with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨W, e, v, len⟩ := ih (fun y m => defined y (List.mem_cons_of_mem _ m))
      (fun y m => nl y (List.mem_cons_of_mem _ m)) (fun j m => sl j (List.mem_cons_of_mem _ m))
    obtain ⟨val, hv⟩ := Option.isSome_iff_exists.mp (defined x (List.mem_cons_self))
    cases val with
    | word w =>
      exact ⟨w :: W, by simp [hv, e], by simp [Sym.value, hv, v], by simp [len]⟩
    | label l =>
      exfalso
      rcases eval_label hv with rfl | ⟨j, rfl, hj⟩
      · exact nl _ List.mem_cons_self l rfl
      · obtain ⟨k, mem⟩ := sl j List.mem_cons_self
        obtain ⟨w, hw⟩ := words _ mem
        rw [hw] at hj
        cases hj

/-- A value of the start newly used as a word that holds a label leaves the
operands with a label. -/
theorem args_label {E : Env} {s s' : Side} {args : List Sym} (use : s.useAll args = some s')
    (defined : ∀ x ∈ args, (Sym.eval E x).isSome)
    (bad : ¬ ∀ u ∈ s'.uses, ∃ w, E.entry[u.1]? = some (.word w))
    (old : ∀ u ∈ s.uses, ∃ w, E.entry[u.1]? = some (.word w)) :
    ∃ l, .label l ∈ args.map (Sym.value E) := by
  obtain ⟨-, -, -, -, -, ⟨more, hu, src⟩, -, -⟩ := Side.useAll_fields use
  apply Classical.byContradiction
  intro none_
  apply bad
  intro u mem
  rw [hu] at mem
  rcases List.mem_append.mp mem with new | o
  · have arg := (src u new).2
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (defined _ arg)
    simp only [Sym.eval] at hv
    cases v with
    | word w => exact ⟨w, hv⟩
    | label l =>
      exfalso
      apply none_
      refine ⟨l, List.mem_map.mpr ⟨_, arg, ?_⟩⟩
      simp [Sym.value, Sym.eval, hv]
  · exact old u o

/-! ## Frames described -/

theorem Stack.intro {E : Env} {s : Side} {stack : List Val} {top : List Sym} {base : Nat}
    (ht : s.top = top) (hb : s.base = base) (b : base ≤ E.entry.length)
    (defined : ∀ x ∈ top, (Sym.eval E x).isSome)
    (eq : stack = top.map (Sym.value E) ++ E.entry.drop base) : Stack E s stack := by
  subst ht hb
  exact ⟨b, defined, eq⟩

theorem Stack.push {E : Env} {s : Side} {stack : List Val} {x : Sym} {v : Val}
    (st : Stack E s stack) (h : Sym.eval E x = some v) : Stack E (s.push x) (v :: stack) := by
  refine ⟨st.base, ?_, ?_⟩
  · intro y mem
    rcases List.mem_cons.mp mem with rfl | m
    · simp [h]
    · exact st.defined y m
  · simp [Side.push, st.eq, Sym.value_of h]

theorem Stack.extend {E : Env} {s : Side} {stack : List Val} (st : Stack E s stack)
    (more : List U256) : Stack { E with results := E.results ++ more } s stack := by
  refine ⟨st.base, ?_, ?_⟩
  · intro x mem
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (st.defined x mem)
    simp [eval_extend hv]
  · rw [st.eq]
    congr 1
    apply List.map_congr_left
    intro x mem
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (st.defined x mem)
    rw [Sym.value_of hv, Sym.value_of (eval_extend hv)]

/-- A frame described by a state, its stack, counter and memory aside. -/
theorem Model.of {E : Env} {s s' : Side} {f f' : Frame} (m : Model E s f) (pc : f'.pc = s'.pc)
    (st : Stack E s' f'.stack) (fits : Fits E s') (eff : s'.effects = s.effects)
    (mem : f'.memory = f.memory) : Model E s' f' := by
  refine ⟨pc, st, fits, by rw [eff]; exact m.results, ?_⟩
  intro b x back
  rw [eff] at back
  obtain ⟨M, wb, wx, hb, hx, hm⟩ := m.stored b x back
  exact ⟨M, wb, wx, hb, hx, by rw [mem]; exact hm⟩

theorem Side.record_fields (s : Side) (o : Op) (args : List Sym) :
    (s.record o args).pc = s.pc + 1 ∧ (s.record o args).base = s.base ∧
      (s.record o args).uses = s.uses ∧
      (s.record o args).effects = s.effects.push ⟨o, args⟩ ∧
      (s.record o args).needs = s.needs.push s.base := by
  unfold Side.record
  split <;> simp [Side.push, Side.next]

theorem Side.record_top (s : Side) (o : Op) (args : List Sym) :
    (s.record o args).top =
      if (stackEffect o).2 = 1 then .result s.effects.size :: s.top else s.top := by
  unfold Side.record
  split <;> simp [Side.push, Side.next, *]

/-- The frame after an effect that goes on, described by the state after it
with the word it left. -/
theorem Model.record_next {E : Env} {s : Side} {f : Frame} {o : Op} {args : List Sym}
    {W : List U256} {rest : List Val} {leaves : List U256} {scene : Scene}
    (m : Model E s { f with stack := rest }) (le : (stackEffect o).2 ≤ 1)
    (words : args.map (Sym.eval E) = W.map (fun w => some (.word w))) (len : W.length = o.takes)
    (h : Limits.unbounded.perform (o.plan f.msg f.block f.toScene W) = .next leaves scene) :
    Model { E with results := E.results ++ [leaves.headD 0] } (s.record o args)
      { f with toScene := scene, pc := f.pc + 1, stack := leaves.map .word ++ rest } := by
  obtain ⟨pc, base, uses, effects, -⟩ := Side.record_fields s o args
  have count := plan_leaves len h
  have st : Stack { E with results := E.results ++ [leaves.headD 0] } s rest :=
    m.stack.extend [leaves.headD 0]
  refine ⟨by simp only at m ⊢; rw [pc, m.pc], ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · by_cases one : (stackEffect o).2 = 1
    · rw [one] at count
      obtain ⟨v, rfl⟩ : ∃ v, leaves = [v] := by
        match leaves, count with
        | [v], _ => exact ⟨v, rfl⟩
      have ev : Sym.eval { E with results := E.results ++ [v] } (.result s.effects.size) =
          some (.word v) := by
        simp [Sym.eval, ← m.results]
      refine Stack.intro (top := .result s.effects.size :: s.top)
        (by rw [Side.record_top]; simp [one]) base m.fits.base ?_ ?_
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | mm
        · simp [ev]
        · exact st.defined x mm
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        rw [st.eq]
        congr 1
        exact (Sym.value_of ev).symm
    · obtain rfl : leaves = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact Stack.intro (top := s.top) (by rw [Side.record_top]; simp [one]) base m.fits.base
        st.defined
        (by simpa using st.eq)
  · rw [base]; exact m.fits.base
  · rw [uses]; exact m.fits.words
  · simp [effects, m.results]
  · intro b x back
    rw [effects, Array.back?_push] at back
    simp only [Option.some.injEq, Effect.mk.injEq] at back
    obtain ⟨rfl, rfl⟩ := back
    match W, words with
    | [wb, wx], words =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at words
      rw [mstore_plan] at h
      cases h
      exact ⟨f.memory, wb, wx, eval_extend words.1, eval_extend words.2.1, rfl⟩

/-- The frame after a call, described by the state after it with the word
the call left. -/
theorem Model.record_call {E : Env} {s : Side} {f : Frame} {o : Op} {args : List Sym}
    {W : List U256} {rest : List Val} {msg : Message} {world : World}
    {resume : Evm.Outcome → World → U256 × Scene}
    (m : Model E s { f with stack := rest }) (len : W.length = o.takes)
    (h : Limits.unbounded.perform (o.plan f.msg f.block f.toScene W) =
      .invoke msg world resume) (out : Evm.Outcome) (w : World) :
    Model { E with results := E.results ++ [(resume out w).1] } (s.record o args)
      { f with toScene := (resume out w).2, pc := f.pc + 1,
               stack := .word (resume out w).1 :: rest } := by
  obtain ⟨pc, base, uses, effects, -⟩ := Side.record_fields s o args
  have one := plan_call len h
  have st : Stack { E with results := E.results ++ [(resume out w).1] } s rest :=
    m.stack.extend [(resume out w).1]
  have ev : Sym.eval { E with results := E.results ++ [(resume out w).1] }
      (.result s.effects.size) = some (.word (resume out w).1) := by
    simp [Sym.eval, ← m.results]
  refine ⟨by simp only at m ⊢; rw [pc, m.pc], ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine Stack.intro (top := .result s.effects.size :: s.top)
      (by rw [Side.record_top]; simp [one]) base m.fits.base ?_ ?_
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | mm
      · simp [ev]
      · exact st.defined x mm
    · simp only [List.map_cons]
      rw [st.eq]
      congr 1
      exact (Sym.value_of ev).symm
  · rw [base]; exact m.fits.base
  · rw [uses]; exact m.fits.words
  · simp [effects, m.results]
  · intro b x back
    rw [effects, Array.back?_push] at back
    simp only [Option.some.injEq, Effect.mk.injEq] at back
    obtain ⟨rfl, -⟩ := back
    simp [stackEffect] at one

end Omegyu.Compile.Assembly.Check
