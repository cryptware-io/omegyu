import Omegyu.Compile.Assembly.Law.Step

/-!
# The step that ends a stretch against the machine

Where the walk ends its stretch at a jump, a conditional jump or a halt, the
frame it describes jumps to the value the target denotes, branches on the
word the condition denotes, or halts as the operation does on the words of
its operands (`Stop`), when the start holds what the walk read; otherwise
the frame fails for a short stack or gets stuck (`Bad`).

Mutations, each made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| a jump ends its stretch at the next atom | `step_ctrl_spec` |
| a halt forgets the depths recorded, `operate_other` restated to match | `step_ctrl_spec` |
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Atom Label Scene Limits halting_halts)
open Omegyu.Evm.Asm (Val Frame Program)

/-- What a frame does where the walk ends its stretch, the state after the
operands are taken off describing the rest. -/
inductive Stop (E : Env) (P : Program) (s' : Side) (f : Frame) : Ctrl → Prop where
  | jump (t : Sym) (rest : List Val) : (Sym.eval E t).isSome →
      Model E s' { f with stack := rest } →
      Evm.Asm.step .unbounded P f = f.jump P (Sym.value E t) rest → Stop E P s' f (.jump t)
  | branch (t c : Sym) (w : U256) (rest : List Val) : (Sym.eval E t).isSome →
      Sym.eval E c = some (.word w) → Model E s' { f with stack := rest } →
      Evm.Asm.step .unbounded P f =
        (if w = 0 then .next { f with pc := f.pc + 1, stack := rest }
         else f.jump P (Sym.value E t) rest) → Stop E P s' f (.branch t c)
  | halt (o : Op) (args : List Sym) (W : List U256) (out : Evm.Outcome) :
      args.map (Sym.eval E) = W.map (fun w => some (.word w)) → W.length = o.takes →
      Limits.unbounded.perform (o.plan f.msg f.block f.toScene W) = .halt out →
      Evm.Asm.step .unbounded P f = .halt out → Stop E P s' f (.halt o args)

/-- A value a frame's start holds where a state of the walk used it as a
word is a word. -/
theorem used_word {E : Env} {s s' : Side} {x : Sym} (use : s.use x = some s')
    (words : ∀ u ∈ s'.uses, ∃ w, E.entry[u.1]? = some (.word w)) {v : Val}
    (h : Sym.eval E x = some v) : ∃ w, v = .word w := by
  obtain ⟨-, -, -, -, -, -, nl, sl⟩ := Side.use_fields use
  cases v with
  | word w => exact ⟨w, rfl⟩
  | label l =>
    rcases eval_label h with rfl | ⟨j, rfl, hj⟩
    · exact absurd rfl (nl l)
    · obtain ⟨k, mem⟩ := sl j rfl
      obtain ⟨w, hw⟩ := words _ mem
      rw [hw] at hj
      cases hj

/-- A conditional jump. -/
theorem branch_spec {E : Env} {P : Program} {s s₁ s' : Side} {f : Frame} {t c : Sym}
    (m : Model E s f) (ht : s.take 2 = ([t, c], s₁)) (hu : s₁.use c = some s')
    (machine : Evm.Asm.step .unbounded P f =
      match f.stack with
      | target :: .word condition :: rest =>
        if condition = 0 then .next { f with pc := f.pc + 1, stack := rest }
        else f.jump P target rest
      | _ :: .label _ :: _ => .stuck
      | _ => .halt (.failed .stackUnderflow)) :
    (Fits E s' → Stop E P s' f (.branch t c)) ∧ (¬ Fits E s' → Bad P f) := by
  obtain ⟨tpc, teff, -, tuses, -⟩ := Side.take_fields s 2
  obtain ⟨upc, utop, ubase, ueff, -, ⟨more, hmore, src⟩, -, -⟩ := Side.use_fields hu
  rw [ht] at tpc teff tuses
  simp only at tpc teff tuses
  constructor
  · intro fits
    have deep : (s.take 2).2.base ≤ E.entry.length := by
      rw [ht]; simp only; rw [← ubase]; exact fits.base
    obtain ⟨-, defined, rest, st, st'⟩ := m.stack.take 2 deep
    simp only [ht] at defined st st'
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (defined c (by simp))
    obtain ⟨w, rfl⟩ := used_word hu fits.words hv
    refine .branch t c w rest (defined t (by simp)) hv
      (m.of (by simp; rw [upc, tpc, m.pc]) (st'.congr utop ubase) fits (by rw [ueff, teff]) rfl) ?_
    rw [machine, st]
    simp [Sym.value_of hv]
  · intro bad
    by_cases deep : (s.take 2).2.base ≤ E.entry.length
    · left
      obtain ⟨-, defined, rest, st, -⟩ := m.stack.take 2 deep
      simp only [ht] at defined st
      have base : s'.base ≤ E.entry.length := by rw [ubase]; simpa [ht] using deep
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (defined c (by simp))
      cases v with
      | label l =>
        rw [machine, st]
        simp [Sym.value_of hv]
      | word w =>
        exfalso
        apply bad ⟨base, ?_⟩
        intro u mem
        rw [hmore] at mem
        rcases List.mem_append.mp mem with new | old
        · have e := (src u new).2
          subst e
          exact ⟨w, hv⟩
        · rw [tuses] at old
          exact m.fits.words u old
    · right
      have short := m.stack.take_short 2 (by omega)
      rw [machine]
      match hs : f.stack with
      | [] => rfl
      | [_] => rfl
      | _ :: _ :: _ => exact absurd short (by simp [hs])

/-- A step of the walk that ends its stretch. -/
theorem step_ctrl_spec {E : Env} {P : Program} {c : Code} {s s' : Side} {f : Frame} {k : Ctrl}
    (m : Model E s f) (rd : Reads c P) (h : step c.atoms s = .ctrl s' k) :
    (Fits E s' → Stop E P s' f k) ∧ (¬ Fits E s' → Bad P f) := by
  have hp : P.atoms[f.pc]? = c.atoms[s.pc]? := by rw [m.pc, rd.atoms]
  rw [step] at h
  split at h
  · cases h
  · cases h
  · cases h
  · cases h
  · next o hl =>
    split at h
    · next kj =>
      split at h
      · next t s₁ ht =>
        cases h
        obtain ⟨tpc, teff, -, tuses, -⟩ := Side.take_fields s 1
        rw [ht] at tpc teff tuses
        simp only at tpc teff tuses
        have machine : Evm.Asm.step .unbounded P f =
            match f.stack with
            | target :: rest => f.jump P target rest
            | [] => .halt (.failed .stackUnderflow) := by
          simp only [Evm.Asm.step, hp, hl, kj] <;> rfl
        constructor
        · intro fits
          obtain ⟨-, defined, rest, st, st'⟩ := m.stack.take 1 (by rw [ht]; exact fits.base)
          simp only [ht] at defined st st'
          refine .jump t rest (defined t (by simp))
            (m.of (by simp; rw [tpc, m.pc]) st' fits teff rfl) ?_
          rw [machine, st]
          rfl
        · intro bad
          right
          have short := m.stack.take_short 1 (by
            rw [ht]
            apply Nat.lt_of_not_le
            intro deep
            exact bad ⟨deep, by rw [tuses]; exact m.fits.words⟩)
          rw [machine, List.eq_nil_of_length_eq_zero (l := f.stack) (by omega)]
      · cases h
    · next kj =>
      split at h
      · next t c' s₁ ht =>
        split at h
        · next s₂ hu =>
          cases h
          exact branch_spec m ht hu (by simp only [Evm.Asm.step, hp, hl, kj] <;> rfl)
        · cases h
      · cases h
    · cases h
    · next kj =>
      cases o <;> simp [Op.kind] at kj <;> simp only at h <;> (try split at h) <;>
        (try split at h) <;> cases h
    · next kj =>
      have machine : Evm.Asm.step .unbounded P f = f.operate .unbounded o := by
        simp only [Evm.Asm.step, hp, hl, kj]
      by_cases hpu : ∃ n v, o = .push n v
      · obtain ⟨n, v, rfl⟩ := hpu
        cases h
      by_cases hj : o = .jumpdest
      · subst hj
        cases h
      rw [operate_other s (fun n v e => hpu ⟨n, v, e⟩) hj] at h
      generalize ht : s.take o.takes = p at h
      obtain ⟨args, s₁⟩ := p
      simp only at h
      cases hu : s₁.useAll args with
      | none => simp [hu] at h
      | some s₂ =>
        simp only [hu] at h
        obtain ⟨op₁, op₂⟩ := take_operands m ht hu machine
        split at h
        · next halts =>
          cases h
          refine ⟨fun fits => ?_, op₂⟩
          obtain ⟨W, rest, st, evals, wlen, -⟩ := op₁ fits
          obtain ⟨out, hout⟩ := halting_halts halts f.msg f.block f.toScene wlen
          exact .halt o args W out evals wlen hout (by rw [machine, operate_halt st wlen hout])
        · split at h
          · split at h <;> cases h
          · cases h

end Omegyu.Compile.Assembly.Check
