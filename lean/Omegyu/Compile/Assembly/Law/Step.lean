import Omegyu.Compile.Assembly.Check
import Omegyu.Compile.Assembly.Law.Model

/-!
# A step of the walk against a step of the machine

Where the walk (`Omegyu/Compile/Assembly/Check/Walk.lean`) goes on from a
state that describes a frame, the frame's step is the walk's: a step that
keeps the scene and is described by the state after it, or an effect on the
words its operands denote (`Next`).  That holds when the start holds what
the state after reads (`Fits`); when it does not, the frame fails for a
short stack or gets stuck on a label (`Bad`).

Mutations, each made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `DUP` reads the value one deeper | `step_next_spec` |
| `POP` forgets the depths recorded | `step_next_spec` |
| a conditional jump does not use its condition as a word | `step_next_spec` |
| a halt forgets the depths recorded | `operate_other` |
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Atom Label Scene Limits mload_written)
open Omegyu.Evm.Asm (Val Frame Program)

/-- A program that the checker reads as `c`. -/
structure Reads (c : Code) (P : Program) : Prop where
  atoms : ∀ i : Nat, c.atoms[i]? = P.atoms[i]?
  target : ∀ l, c.target l = P.target l

/-- A frame stuck or failing for a short stack at its next step. -/
def Bad (P : Program) (f : Frame) : Prop :=
  Evm.Asm.step .unbounded P f = .stuck ∨
    Evm.Asm.step .unbounded P f = .halt (.failed .stackUnderflow)

/-- What a frame does where the walk goes on. -/
inductive Next (E : Env) (P : Program) (s s' : Side) (f : Frame) : Prop where
  /-- A step that keeps the scene. -/
  | pure (f' : Frame) : Evm.Asm.step .unbounded P f = .next f' → Model E s' f' →
      f'.toScene = f.toScene → f'.msg = f.msg → f'.block = f.block →
      s'.effects = s.effects → Next E P s s' f
  /-- An effect on the words its operands denote. -/
  | effect (o : Op) (args : List Sym) (s₀ : Side) (W : List U256) (rest : List Val) :
      s' = s₀.record o args → s₀.effects = s.effects → s₀.needs = s.needs →
      Model E s₀ { f with stack := rest } → f.stack = W.map .word ++ rest →
      args.map (Sym.eval E) = W.map (fun w => some (.word w)) → W.length = o.takes →
      (stackEffect o).2 ≤ 1 → Evm.Asm.step .unbounded P f = f.operate .unbounded o →
      Next E P s s' f

theorem Fits.congr {E : Env} {s s' : Side} (fits : Fits E s) (base : s'.base = s.base)
    (uses : s'.uses = s.uses) : Fits E s' :=
  ⟨base ▸ fits.base, uses ▸ fits.words⟩

theorem Stack.congr {E : Env} {s s' : Side} {stack : List Val} (st : Stack E s stack)
    (top : s'.top = s.top) (base : s'.base = s.base) : Stack E s' stack :=
  Stack.intro top base st.base st.defined st.eq

theorem Sym.eval_value {E : Env} {x : Sym} (h : (Sym.eval E x).isSome) :
    Sym.eval E x = some (Sym.value E x) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [hv, Sym.value_of hv]

theorem Stack.next {E : Env} {s : Side} {stack : List Val} (st : Stack E s stack) :
    Stack E s.next stack := st.congr rfl rfl

theorem operate_next {f : Frame} {o : Op} {W : List U256} {rest : List Val}
    {leaves : List U256} {scene : Scene} (st : f.stack = W.map .word ++ rest)
    (len : W.length = o.takes)
    (h : Limits.unbounded.perform (o.plan f.msg f.block f.toScene W) = .next leaves scene) :
    f.operate .unbounded o =
      .next { f with toScene := scene, pc := f.pc + 1, stack := leaves.map .word ++ rest } := by
  rw [operate_words st len, h]

theorem operate_halt {f : Frame} {o : Op} {W : List U256} {rest : List Val} {out : Evm.Outcome}
    (st : f.stack = W.map .word ++ rest) (len : W.length = o.takes)
    (h : Limits.unbounded.perform (o.plan f.msg f.block f.toScene W) = .halt out) :
    f.operate .unbounded o = .halt out := by
  rw [operate_words st len, h]

theorem kind_leaves {o : Op} (k : o.kind = .operation) : (stackEffect o).2 ≤ 1 := by
  cases o <;> simp [Op.kind, stackEffect] at k ⊢

/-- The values a stack holds where the walk read them. -/
theorem Stack.getElem? {E : Env} {s : Side} {stack : List Val} (st : Stack E s stack) {i : Nat}
    {x : Sym} (h : s.top[i]? = some x) : stack[i]? = some (Sym.value E x) := by
  rw [st.eq, List.getElem?_append_left (by simp; exact (List.getElem?_eq_some_iff.mp h).1)]
  simp [h]

/-- `operate` on an operation other than a push or `JUMPDEST`. -/
theorem operate_other (s : Side) {o : Op} (np : ∀ n v, o ≠ .push n v) (nj : o ≠ .jumpdest) :
    operate s o =
      match s.take o.takes with
      | (args, s) =>
        match s.useAll args with
        | none => .fail s!"uses a label as a word at {s.pc}"
        | some s =>
          if halting o then .ctrl s (.halt o args)
          else if isPure o then
            match Sym.apply o args with
            | some v => .next (s.push v).next
            | none => .fail s!"pure operation of {args.length} operands"
          else .next (effect s o args) := by
  cases o <;> first | rfl | (exfalso; exact np _ _ rfl) | exact absurd rfl nj

theorem effect_fields (s : Side) (o : Op) (args : List Sym) :
    (effect s o args).pc = s.pc + 1 ∧ (effect s o args).base = s.base ∧
      (effect s o args).uses = s.uses := by
  rcases Side.effect_eq s o args with e | ⟨a, x, -, -, -, e⟩ <;> rw [e]
  · exact ⟨(Side.record_fields s o args).1, (Side.record_fields s o args).2.1,
      (Side.record_fields s o args).2.2.1⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- The operands of an operation taken off a frame the walk describes. -/
theorem take_operands {E : Env} {P : Program} {s s₁ s₂ : Side} {f : Frame} {o : Op}
    {args : List Sym} (m : Model E s f) (ht : s.take o.takes = (args, s₁))
    (hu : s₁.useAll args = some s₂)
    (machine : Evm.Asm.step .unbounded P f = f.operate .unbounded o) :
    (Fits E s₂ → ∃ (W : List U256) (rest : List Val), f.stack = W.map .word ++ rest ∧
      args.map (Sym.eval E) = W.map (fun w => some (.word w)) ∧ W.length = o.takes ∧
      Model E s₂ { f with stack := rest }) ∧ (¬ Fits E s₂ → Bad P f) := by
  obtain ⟨tpc, teff, tneeds, tuses, -⟩ := Side.take_fields s o.takes
  obtain ⟨upc, utop, ubase, ueff, -, -, -, -⟩ := Side.useAll_fields hu
  rw [ht] at tpc teff tneeds tuses
  simp only at tpc teff tneeds tuses
  constructor
  · intro fits
    have deep : (s.take o.takes).2.base ≤ E.entry.length := by
      rw [ht]; simp only; rw [← ubase]; exact fits.base
    obtain ⟨len, defined, rest, st, st'⟩ := m.stack.take o.takes deep
    simp only [ht] at len defined st st'
    obtain ⟨W, evals, values, wlen⟩ := args_words hu fits.words defined
    refine ⟨W, rest, by rw [st, values], evals, by omega, ?_⟩
    exact m.of (by simp; rw [upc, tpc, m.pc]) (st'.congr utop ubase) fits
      (by rw [ueff, teff]) rfl
  · intro bad
    by_cases deep : (s.take o.takes).2.base ≤ E.entry.length
    · left
      obtain ⟨len, defined, rest, st, -⟩ := m.stack.take o.takes deep
      simp only [ht] at len defined st
      have old : ∀ u ∈ s₁.uses, ∃ w, E.entry[u.1]? = some (.word w) := by
        rw [tuses]; exact m.fits.words
      have base : s₂.base ≤ E.entry.length := by rw [ubase]; simpa [ht] using deep
      obtain ⟨l, mem⟩ := args_label hu defined (fun w => bad ⟨base, w⟩) old
      rw [machine]
      exact operate_label st (by simp; omega) mem
    · right
      rw [machine]
      exact operate_short (m.stack.take_short o.takes (by omega))

/-- An operation of kind `operation`. -/
theorem operate_spec {E : Env} {P : Program} {s s' : Side} {f : Frame} {o : Op}
    (m : Model E s f) (k : o.kind = .operation) (h : operate s o = .next s')
    (machine : Evm.Asm.step .unbounded P f = f.operate .unbounded o) :
    (Fits E s' → Next E P s s' f) ∧ (¬ Fits E s' → Bad P f) := by
  by_cases hp : ∃ n v, o = .push n v
  · obtain ⟨n, v, rfl⟩ := hp
    cases h
    have fits : Fits E (s.push (.word v)).next := m.fits.congr rfl rfl
    refine ⟨fun _ => .pure { f with pc := f.pc + 1, stack := .word v :: f.stack } ?_ ?_
      rfl rfl rfl rfl, fun bad => absurd fits bad⟩
    · rw [machine]
      exact operate_next (f := f) (o := .push n v) (W := []) (rest := f.stack) (by simp) rfl rfl
    · exact m.of (by simp [Side.next, Side.push, m.pc]) ((m.stack.push (x := .word v) rfl).next)
        fits rfl rfl
  by_cases hj : o = .jumpdest
  · subst hj
    cases h
    have fits : Fits E s.next := m.fits.congr rfl rfl
    refine ⟨fun _ => .pure { f with pc := f.pc + 1 } ?_ ?_ rfl rfl rfl rfl,
      fun bad => absurd fits bad⟩
    · rw [machine]
      exact operate_next (f := f) (o := .jumpdest) (W := []) (rest := f.stack) (by simp) rfl rfl
    · exact m.of (by simp [Side.next, m.pc]) m.stack.next fits rfl rfl
  rw [operate_other s (fun n v e => hp ⟨n, v, e⟩) hj] at h
  generalize ht : s.take o.takes = p at h
  obtain ⟨args, s₁⟩ := p
  simp only at h
  cases hu : s₁.useAll args with
  | none => simp [hu] at h
  | some s₂ =>
    simp only [hu] at h
    obtain ⟨op₁, op₂⟩ := take_operands m ht hu machine
    obtain ⟨-, teff, tneeds, -, -⟩ := Side.take_fields s o.takes
    obtain ⟨-, -, -, ueff, uneeds, -, -, -⟩ := Side.useAll_fields hu
    rw [ht] at teff tneeds
    simp only at teff tneeds
    have eff : s₂.effects = s.effects := ueff.trans teff
    split at h
    · cases h
    split at h
    · next pure =>
      split at h
      · next v ha =>
        cases h
        refine ⟨fun fits => ?_, fun bad => op₂ (fun fits => bad (fits.congr rfl rfl))⟩
        obtain ⟨W, rest, st, evals, wlen, m₂⟩ := op₁ (fits.congr rfl rfl)
        obtain ⟨x, fo⟩ := fold_total pure wlen
        have ev := Sym.apply_eval ha evals fo
        have fpc : f.pc = s₂.pc := m₂.pc
        refine .pure { f with pc := f.pc + 1, stack := .word x :: rest } ?_ ?_ rfl rfl rfl eff
        · rw [machine, operate_next st wlen (by rw [fold_plan fo, Limits.perform_unbounded])]
          rfl
        · exact m₂.of (by simp [Side.next, Side.push, fpc]) (m₂.stack.push ev).next fits rfl rfl
      · cases h
    · cases h
      obtain ⟨-, ebase, euses⟩ := effect_fields s₂ o args
      refine ⟨fun fits => ?_, fun bad => op₂ (fun fits => bad (fits.congr ebase euses))⟩
      obtain ⟨W, rest, st, evals, wlen, m₂⟩ := op₁ (fits.congr ebase.symm euses.symm)
      rcases Side.effect_eq s₂ o args with e | ⟨a, x, rfl, rfl, back, e⟩
      · exact .effect o args s₂ W rest e eff (uneeds.trans tneeds) m₂ st evals wlen
          (kind_leaves k) machine
      · rw [e] at fits ⊢
        obtain ⟨M, wb, wx, hb, hx, hm⟩ := m.stored a x (by rw [← eff]; exact back)
        obtain ⟨wa, rfl⟩ : ∃ wa, W = [wa] := by
          match W, wlen with
          | [wa], _ => exact ⟨wa, rfl⟩
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, hb,
          Option.some.injEq, Val.word.injEq] at evals
        subst evals
        have fpc : f.pc = s₂.pc := m₂.pc
        refine .pure { f with pc := f.pc + 1, stack := .word wx :: rest } ?_ ?_ rfl rfl rfl eff
        · rw [machine, operate_next st wlen (mload_written hm f.msg f.block)]
          rfl
        · exact m₂.of (by simp [Side.next, Side.push, fpc]) (m₂.stack.push hx).next fits rfl rfl

/-- A step that only pushes a value. -/
theorem push_spec {E : Env} {P : Program} {s : Side} {f : Frame} {x : Sym} {v : Val}
    (m : Model E s f) (ev : Sym.eval E x = some v)
    (machine : Evm.Asm.step .unbounded P f = f.advance .unbounded f.toScene (v :: f.stack)) :
    (Fits E (s.push x).next → Next E P s (s.push x).next f) ∧
      (¬ Fits E (s.push x).next → Bad P f) := by
  have fits : Fits E (s.push x).next := m.fits.congr rfl rfl
  refine ⟨fun _ => .pure { f with pc := f.pc + 1, stack := v :: f.stack } ?_ ?_ rfl rfl rfl rfl,
    fun bad => absurd fits bad⟩
  · rw [machine]; rfl
  · exact m.of (by simp [Side.next, Side.push, m.pc]) (m.stack.push ev).next fits rfl rfl

/-- A move of the stack's values. -/
theorem move_spec {E : Env} {P : Program} {s s' : Side} {f : Frame} {o : Op}
    (m : Model E s f) (k : o.kind = .move)
    (h : (match o with
      | .pop => Move.next (s.take 1).2.next
      | .dup n =>
        let s := s.fill (n.val + 1)
        match s.top[n.val]? with
        | some v => .next (s.push v).next
        | none => .fail "dup"
      | .swap n =>
        let s := s.fill (n.val + 2)
        match s.top with
        | top :: rest =>
          match rest[n.val]? with
          | some deep => .next { s with top := deep :: rest.set n.val top }.next
          | none => .fail "swap"
        | [] => .fail "swap"
      | _ => .fail "move") = .next s')
    (machine : Evm.Asm.step .unbounded P f =
      match o.move f.stack with
      | some stack => f.advance .unbounded f.toScene stack
      | none => .halt (.failed .stackUnderflow)) :
    (Fits E s' → Next E P s s' f) ∧ (¬ Fits E s' → Bad P f) := by
  have old := m.fits.words
  cases o <;> try (simp [Op.kind] at k; done)
  · -- `POP`
    cases h
    obtain ⟨tpc, teff, -, tuses, -⟩ := Side.take_fields s 1
    constructor
    · intro fits
      obtain ⟨len, -, rest, st, st'⟩ := m.stack.take 1 fits.base
      obtain ⟨t, ht⟩ : ∃ t, (s.take 1).1 = [t] := by
        match (s.take 1).1, len with
        | [t], _ => exact ⟨t, rfl⟩
      rw [ht] at st
      refine .pure { f with pc := f.pc + 1, stack := rest } ?_ ?_ rfl rfl rfl teff
      · rw [machine, st]; rfl
      · exact m.of (by simp [Side.next, tpc, m.pc]) st'.next fits teff rfl
    · intro bad
      right
      have short := m.stack.take_short 1 (by
        apply Nat.lt_of_not_le
        intro deep
        exact bad ⟨deep, by simp only [Side.next]; rw [tuses]; exact old⟩)
      rw [machine, List.eq_nil_of_length_eq_zero (l := f.stack) (by omega)]
      rfl
  · -- `DUPn`
    next n =>
    simp only at h
    split at h
    · next v hv =>
      cases h
      obtain ⟨fpc, feff, -, fuses, -⟩ := Side.fill_fields s (n.val + 1)
      constructor
      · intro fits
        obtain ⟨st, -⟩ := m.stack.fill (n.val + 1) fits.base
        have ev := Sym.eval_value (st.defined v (List.mem_of_getElem? hv))
        refine .pure { f with pc := f.pc + 1, stack := Sym.value E v :: f.stack } ?_ ?_
          rfl rfl rfl feff
        · rw [machine]
          simp only [Op.move, st.getElem? hv, Option.map_some]
          rfl
        · exact m.of (by simp [Side.next, Side.push, fpc, m.pc]) (st.push ev).next fits feff rfl
      · intro bad
        right
        have short := m.stack.short (n.val + 1) (by
          apply Nat.lt_of_not_le
          intro deep
          exact bad ⟨deep, by simp only [Side.next, Side.push]; rw [fuses]; exact old⟩)
        rw [machine]
        simp [Op.move, List.getElem?_eq_none (show f.stack.length ≤ n.val by omega)]
    · cases h
  · -- `SWAPn`
    next n =>
    simp only at h
    split at h
    · next top rest htop =>
      split at h
      · next deep hd =>
        cases h
        obtain ⟨fpc, feff, -, fuses, -⟩ := Side.fill_fields s (n.val + 2)
        constructor
        · intro fits
          obtain ⟨st, -⟩ := m.stack.fill (n.val + 2) fits.base
          have hn : n.val < rest.length := (List.getElem?_eq_some_iff.mp hd).1
          have eq := st.eq
          rw [htop] at eq
          refine .pure { f with pc := f.pc + 1, stack := Sym.value E deep ::
            ((rest.set n.val top).map (Sym.value E) ++ E.entry.drop (s.fill (n.val + 2)).base) }
            ?_ ?_ rfl rfl rfl feff
          · rw [machine, eq]
            simp only [List.map_cons, List.cons_append, Op.move]
            rw [List.getElem?_append_left (by simpa using hn)]
            simp only [List.getElem?_map, hd, Option.map_some]
            rw [List.set_append_left _ _ (by simpa using hn), ← List.map_set]
            rfl
          · refine m.of (by simp [Side.next, fpc, m.pc]) ?_ fits feff rfl
            refine Stack.intro rfl rfl st.base ?_ rfl
            intro x mem
            apply st.defined
            rw [htop]
            rcases List.mem_cons.mp mem with rfl | mem
            · exact List.mem_cons_of_mem _ (List.mem_of_getElem? hd)
            · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
              · exact List.mem_cons_of_mem _ mem
              · exact List.mem_cons_self
        · intro bad
          right
          have short := m.stack.short (n.val + 2) (by
            apply Nat.lt_of_not_le
            intro deep
            exact bad ⟨deep, by simp only [Side.next]; rw [fuses]; exact old⟩)
          rw [machine]
          match hs : f.stack with
          | [] => rfl
          | a :: R =>
            rw [hs] at short
            simp at short
            simp [Op.move, List.getElem?_eq_none (show R.length ≤ n.val by omega)]
      · cases h
    · cases h

/-- A step of the walk that goes on. -/
theorem step_next_spec {E : Env} {P : Program} {c : Code} {s s' : Side} {f : Frame}
    (m : Model E s f) (rd : Reads c P) (ce : P.codeEnd = E.codeEnd)
    (h : step c.atoms s = .next s') :
    (Fits E s' → Next E P s s' f) ∧ (¬ Fits E s' → Bad P f) := by
  have hp : P.atoms[f.pc]? = c.atoms[s.pc]? := by rw [m.pc, rd.atoms]
  rw [step] at h
  split at h
  · cases h
  · next l hl =>
    cases h
    have fits : Fits E s.next := m.fits.congr rfl rfl
    refine ⟨fun _ => .pure { f with pc := f.pc + 1 } ?_ ?_ rfl rfl rfl rfl,
      fun bad => absurd fits bad⟩
    · simp only [Evm.Asm.step, hp, hl]
      exact operate_next (f := f) (o := .jumpdest) (W := []) (rest := f.stack) (by simp) rfl rfl
    · exact m.of (by simp [Side.next, m.pc]) m.stack.next fits rfl rfl
  · next l hl =>
    cases h
    exact push_spec m rfl (by simp only [Evm.Asm.step, hp, hl])
  · next e hl =>
    cases h
    exact push_spec m (v := .word (BitVec.ofNat 256 (P.codeEnd + e)))
      (by simp [Sym.eval, ce]) (by simp only [Evm.Asm.step, hp, hl])
  · next o hl =>
    split at h
    · next k =>
      split at h <;> cases h
    · next k =>
      split at h
      · split at h <;> cases h
      · cases h
    · cases h
    · next k =>
      exact move_spec m k h (by simp only [Evm.Asm.step, hp, hl, k] <;> rfl)
    · next k =>
      exact operate_spec m k h (by simp only [Evm.Asm.step, hp, hl, k])

end Omegyu.Compile.Assembly.Check
