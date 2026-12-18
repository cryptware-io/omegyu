import Omegyu.Evm.Machine

/-!
# Laws of the machine

A run that does not run out of steps ends the same with more
(`execute_mono`), and a run that exhausts no stand-in for gas ends the same
without the limits (`execute_unbounded`).  Both need a callee that exhausts
one to end the transaction: resumed with 0, its caller would go on
differently with more steps or no limits.  `jumpdests` marks exactly the
`JUMPDEST` instructions read from the start of code (`jumpdests_iff`).

Mutations of `Evm/Machine.lean`, each made, seen to be rejected here and
undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| a callee that exhausts a stand-in for gas is resumed (`Result.settle`) | `Frame.run_mono` |
| a stack over the limit fails as an underflow (`Frame.advance`) | `Frame.advance_cut` |
| the loop of `jumpdests` moves on by a byte, not by an instruction | `jumpdests_eq` |
-/

namespace Omegyu.Evm

/-! ## Steps -/

theorem answer_runs {budget : Option Nat} {depth : Nat} {msg : Message} {world : World} {callee : Unit → Result}
    (shallow : ¬ callDepth ≤ depth) (code : msg.code.size ≠ 0) :
    answer budget depth msg world callee = (callee ()).settle := by
  simp [answer, shallow, code]

/-- A run that does not run out of steps ends the same with more. -/
theorem Frame.run_mono {limits : Limits} {fuel fuel' : Nat} (more : fuel ≤ fuel') {depth : Nat}
    {start : World} {f : Frame}
    (ended : (Frame.run limits fuel depth start f).outcome ≠ .failed .outOfSteps) :
    Frame.run limits fuel' depth start f = Frame.run limits fuel depth start f := by
  induction fuel generalizing fuel' depth start f with
  | zero => simp [Frame.run] at ended
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, fuel' = m + 1 := ⟨fuel' - 1, by omega⟩
    have le : n ≤ m := by omega
    rw [Frame.run] at ended
    rw [Frame.run, Frame.run]
    generalize step f limits = s at ended ⊢
    cases s with
    | next f' => exact ih le ended
    | halt o => cases o <;> rfl
    | call sub =>
      simp only at ended ⊢
      by_cases shallow : callDepth ≤ depth
      · simp only [answer, shallow, ite_true] at ended ⊢
        exact ih le ended
      by_cases code : sub.msg.code.size = 0
      · simp only [answer, shallow, code, ite_true, ite_false] at ended ⊢
        exact ih le ended
      rw [answer_runs shallow code] at ended ⊢
      rw [answer_runs shallow code]
      have callee : Frame.run limits m (depth + 1) sub.world (.enter f.block sub.msg sub.world) =
          Frame.run limits n (depth + 1) sub.world (.enter f.block sub.msg sub.world) := by
        apply ih le
        intro out
        apply ended
        simp [Result.settle, out, Outcome.exhausted, Fault.exhausts]
      rw [callee]
      generalize
        (Frame.run limits n (depth + 1) sub.world (.enter f.block sub.msg sub.world)).settle
        = e at ended ⊢
      cases e with
      | error r => rfl
      | ok p => exact ih le ended

/-- A message that does not run out of steps ends the same with more. -/
theorem execute_mono {fuel fuel' : Nat} (more : fuel ≤ fuel') {block : Block} {msg : Message}
    {world : World} {limits : Limits}
    (ended : (execute fuel block msg world limits).outcome ≠ .failed .outOfSteps) :
    execute fuel' block msg world limits = execute fuel block msg world limits := by
  unfold execute at ended ⊢
  split
  · rfl
  · next code =>
    simp only [code, ite_false] at ended
    exact Frame.run_mono more ended

/-! ## Limits -/

theorem Limits.overflows_unbounded (size : Nat) : Limits.unbounded.overflows size = false := rfl

theorem Limits.perform_cut (limits : Limits) (plan : Plan) :
    limits.perform plan = Limits.unbounded.perform plan ∨
      limits.perform plan = .halt (.failed .memoryLimit) := by
  cases plan with
  | fault => exact .inl rfl
  | reach ranges effect =>
    simp only [Limits.perform]
    split
    · left
      have all : ranges.all Limits.unbounded.allows = true := by
        simp [Limits.allows, Limits.unbounded]
      simp [all]
    · exact .inr rfl

/-- A step under some limits is the step under none, or it stops at a limit. -/
def Step.Cut (limits : Limits) (s : Limits → Step) : Prop :=
  s limits = s .unbounded ∨ s limits = .halt (.failed .memoryLimit) ∨
    s limits = .halt (.failed .stackOverflow)

theorem Frame.advance_cut (limits : Limits) (f : Frame) (pc : Nat) (scene : Scene)
    (stack : List U256) : Step.Cut limits (f.advance · pc scene stack) := by
  simp only [Step.Cut, Frame.advance, Limits.overflows_unbounded, Bool.false_eq_true, ite_false]
  split
  · exact .inr (.inr rfl)
  · exact .inl rfl

theorem Frame.operate_cut (limits : Limits) (f : Frame) (op : Op) :
    Step.Cut limits (f.operate · op) := by
  simp only [Step.Cut, Frame.operate]
  cases operands? op.takes f.stack with
  | none => exact .inl rfl
  | some p =>
    obtain ⟨args, rest⟩ := p
    dsimp only
    rcases Limits.perform_cut limits (op.plan f.msg f.block f.toScene args) with same | cut
    · rw [same]
      split
      · exact Frame.advance_cut limits f _ _ _
      · exact .inl rfl
      · exact .inl rfl
    · rw [cut]
      exact .inr (.inl rfl)

theorem step_cut (f : Frame) (limits : Limits) : Step.Cut limits (step f ·) := by
  simp only [Step.Cut, step]
  cases (Op.decode f.msg.code f.pc).kind <;> dsimp only
  · exact .inl rfl
  · exact .inl rfl
  · exact Frame.advance_cut limits f _ _ _
  · split
    · exact Frame.advance_cut limits f _ _ _
    · exact .inl rfl
  · exact Frame.operate_cut limits f _

/-- A run that exhausts no stand-in for gas ends the same with no limits. -/
theorem Frame.run_unbounded {limits : Limits} {fuel depth : Nat} {start : World} {f : Frame}
    (ended : (Frame.run limits fuel depth start f).outcome.exhausted = false) :
    Frame.run .unbounded fuel depth start f = Frame.run limits fuel depth start f := by
  induction fuel generalizing depth start f with
  | zero => simp [Frame.run, Outcome.exhausted, Fault.exhausts] at ended
  | succ n ih =>
    rw [Frame.run] at ended
    rw [Frame.run, Frame.run]
    rcases step_cut f limits with same | cut | cut
    · rw [show step f .unbounded = step f limits from same.symm]
      generalize step f limits = s at ended ⊢
      cases s with
      | next f' => exact ih ended
      | halt o => cases o <;> rfl
      | call sub =>
        simp only at ended ⊢
        by_cases shallow : callDepth ≤ depth
        · simp only [answer, shallow, ite_true] at ended ⊢
          exact ih ended
        by_cases code : sub.msg.code.size = 0
        · simp only [answer, shallow, code, ite_true, ite_false] at ended ⊢
          exact ih ended
        rw [answer_runs shallow code] at ended ⊢
        rw [answer_runs shallow code]
        have callee :
            Frame.run .unbounded n (depth + 1) sub.world (.enter f.block sub.msg sub.world) =
              Frame.run limits n (depth + 1) sub.world (.enter f.block sub.msg sub.world) := by
          apply ih
          cases out : (Frame.run limits n (depth + 1) sub.world
              (.enter f.block sub.msg sub.world)).outcome.exhausted
          · rfl
          · simp [Result.settle, out] at ended
        rw [callee]
        generalize (Frame.run limits n (depth + 1) sub.world
          (.enter f.block sub.msg sub.world)).settle = e at ended ⊢
        cases e with
        | error r => rfl
        | ok p => exact ih ended
    · simp [show step f limits = _ from cut, Outcome.exhausted, Fault.exhausts] at ended
    · simp [show step f limits = _ from cut, Outcome.exhausted, Fault.exhausts] at ended

/-- A message that exhausts no stand-in for gas ends the same with no limits. -/
theorem execute_unbounded {fuel : Nat} {block : Block} {msg : Message} {world : World}
    {limits : Limits} (ended : (execute fuel block msg world limits).outcome.exhausted = false) :
    execute fuel block msg world .unbounded = execute fuel block msg world limits := by
  unfold execute at ended ⊢
  split
  · rfl
  · next code =>
    simp only [code, ite_false] at ended
    exact Frame.run_unbounded ended

/-! ## Jump destinations -/

/-- The positions where the instructions of code start, read from its start. -/
inductive Boundary (code : ByteArray) (decode : Decoder) : Nat → Prop
  | start : Boundary code decode 0
  | next {p : Nat} : Boundary code decode p → p < code.size →
      Boundary code decode (p + (decode code p).size)

theorem Op.size_pos (op : Op) : 0 < op.size := by
  unfold Op.size
  split <;> omega

/-- The position of the instruction after `n` read from the start of code,
or the end where they ran out. -/
private def walk (code : ByteArray) (decode : Decoder) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if walk code decode n < code.size then
      walk code decode n + (decode code (walk code decode n)).size
    else walk code decode n

/-- A turn of the loop of `jumpdests`. -/
private def mark (code : ByteArray) (decode : Decoder) (s : Array Bool × Nat) : Array Bool × Nat :=
  if s.2 < code.size then
    (if decode code s.2 == .jumpdest then s.1.set! s.2 true else s.1,
      s.2 + (decode code s.2).size)
  else s

/-- A loop that always goes on is a fold. -/
theorem forIn_yield {β : Type} {l : List Nat} {f : Nat → β → Id (ForInStep β)}
    {g : Nat → β → β} (h : ∀ a b, f a b = pure (.yield (g a b))) (init : β) :
    forIn l init f = pure (l.foldl (fun b a => g a b) init) := by
  have : f = fun a b => pure (.yield (g a b)) := by funext a b; exact h a b
  subst this
  exact List.forIn_pure_yield_eq_foldl _ _

/-- `g` applied `n` times. -/
private def iter {β : Type} (g : β → β) : Nat → β → β
  | 0, b => b
  | n + 1, b => g (iter g n b)

private theorem iter_comm {β : Type} (g : β → β) (n : Nat) (b : β) :
    iter g n (g b) = g (iter g n b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter, ih]

private theorem foldl_range' {β : Type} (g : β → β) (s n : Nat) (init : β) :
    (List.range' s n).foldl (fun b _ => g b) init = iter g n init := by
  induction n generalizing s init with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, ih, iter_comm]
    rfl

/-- The loop of `jumpdests` is `mark` iterated once per byte. -/
private theorem jumpdests_eq (code : ByteArray) (decode : Decoder) :
    jumpdests code decode =
      (iter (mark code decode) code.size (Array.replicate code.size false, 0)).1 := by
  unfold jumpdests
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range']
  rw [forIn_yield (g := fun _ => mark code decode)]
  · simp only [Std.Legacy.Range.size, foldl_range']
    simp
    rfl
  · intro a b
    simp only [mark]
    split <;> (try split) <;> simp_all

private theorem getD_set! (a : Array Bool) (p q : Nat) :
    (a.set! p true).getD q false = (decide (p = q ∧ q < a.size) || a.getD q false) := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases e : p = q
  · subst e
    by_cases h : p < a.size <;> simp [h]
  · simp [e]

private theorem mark_iterate (code : ByteArray) (decode : Decoder) (k : Nat) :
    let s := iter (mark code decode) k (Array.replicate code.size false, 0)
    s.2 = walk code decode k ∧ s.1.size = code.size ∧
      ∀ q, s.1.getD q false = true ↔
        ∃ j < k, walk code decode j = q ∧ q < code.size ∧ decode code q = .jumpdest := by
  induction k with
  | zero =>
    refine ⟨rfl, by simp [iter], fun q => ?_⟩
    simp only [iter, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> simp
  | succ k ih =>
    obtain ⟨pos, size, marks⟩ := ih
    simp only [iter]
    generalize iter (mark code decode) k (Array.replicate code.size false, 0) = s at pos size marks
    obtain ⟨v, p⟩ := s
    simp only at pos size marks
    subst pos
    simp only [mark, walk]
    split
    · next inside =>
      refine ⟨rfl, ?_, fun q => ?_⟩
      · split <;> simp [Array.size_setIfInBounds, Array.set!_eq_setIfInBounds, size]
      · split
        · next jd =>
          rw [getD_set!, Bool.or_eq_true, decide_eq_true_eq, marks, size]
          constructor
          · rintro (⟨rfl, lt⟩ | ⟨j, lt, w, h⟩)
            · exact ⟨k, by omega, rfl, lt, by simpa using jd⟩
            · exact ⟨j, by omega, w, h⟩
          · rintro ⟨j, lt, w, h⟩
            by_cases e : j = k
            · subst e; exact .inl ⟨w, h.1⟩
            · exact .inr ⟨j, by omega, w, h⟩
        · next jd =>
          rw [marks]
          constructor
          · rintro ⟨j, lt, w, h⟩
            exact ⟨j, by omega, w, h⟩
          · rintro ⟨j, lt, w, h⟩
            by_cases e : j = k
            · subst e; subst w; exact absurd (by simpa using h.2) jd
            · exact ⟨j, by omega, w, h⟩
    · next outside =>
      refine ⟨rfl, size, fun q => ?_⟩
      rw [marks]
      constructor
      · rintro ⟨j, lt, w, h⟩
        exact ⟨j, by omega, w, h⟩
      · rintro ⟨j, lt, w, h⟩
        by_cases e : j = k
        · subst e; subst w; exact absurd h.1 outside
        · exact ⟨j, by omega, w, h⟩

private theorem walk_le (code : ByteArray) (decode : Decoder) (j : Nat) :
    walk code decode j ≤ walk code decode (j + 1) := by
  simp only [walk]
  split <;> omega

private theorem le_walk (code : ByteArray) (decode : Decoder) :
    ∀ j, walk code decode j < code.size → j ≤ walk code decode j
  | 0, _ => Nat.zero_le _
  | j + 1, lt => by
    have before : walk code decode j < code.size := Nat.lt_of_le_of_lt (walk_le code decode j) lt
    have := le_walk code decode j before
    have pos := Op.size_pos (decode code (walk code decode j))
    simp only [walk, before, ite_true]
    omega

private theorem boundary_walk (code : ByteArray) (decode : Decoder) :
    ∀ j, Boundary code decode (walk code decode j)
  | 0 => .start
  | j + 1 => by
    simp only [walk]
    split
    · exact .next (boundary_walk code decode j) ‹_›
    · exact boundary_walk code decode j

private theorem walk_of_boundary {code : ByteArray} {decode : Decoder} {p : Nat}
    (b : Boundary code decode p) : ∃ j, walk code decode j = p := by
  induction b with
  | start => exact ⟨0, rfl⟩
  | next _ lt ih =>
    obtain ⟨j, rfl⟩ := ih
    exact ⟨j + 1, by simp [walk, lt]⟩

/-- `jumpdests` marks the positions of the `JUMPDEST` instructions of code,
read from its start, and no byte of a push's data. -/
theorem jumpdests_iff (code : ByteArray) (p : Nat) (decode : Decoder := Op.decode) :
    (jumpdests code decode).getD p false = true ↔
      Boundary code decode p ∧ p < code.size ∧ decode code p = .jumpdest := by
  rw [jumpdests_eq]
  obtain ⟨_, _, marks⟩ := mark_iterate code decode code.size
  rw [marks]
  constructor
  · rintro ⟨j, _, rfl, h⟩
    exact ⟨boundary_walk code decode j, h⟩
  · rintro ⟨b, lt, jd⟩
    obtain ⟨j, rfl⟩ := walk_of_boundary b
    exact ⟨j, Nat.lt_of_le_of_lt (le_walk code decode j lt) lt, rfl, lt, jd⟩

/-- Agreement along one scan suffices in both directions. A decoder
cannot introduce a new destination in a push operand or skip a label
in the common prefix. The suffix may have a different interpretation. -/
theorem jumpdests_congr {code : ByteArray} {a b : Decoder} {n : Nat}
    (agree : ∀ p, Boundary code a p → p < n → a code p = b code p)
    {p : Nat} (inside : p < n) :
    (jumpdests code a).getD p false = (jumpdests code b).getD p false := by
  have fwd {q : Nat} (h : Boundary code a q) (lt : q < n) : Boundary code b q := by
    induction h with
    | start => exact .start
    | @next j prev valid ih =>
      have small : j < n := by omega
      rw [agree j prev small]
      exact .next (ih small) valid
  have back {q : Nat} (h : Boundary code b q) (lt : q < n) : Boundary code a q := by
    induction h with
    | start => exact .start
    | @next j _ valid ih =>
      have small : j < n := by omega
      have prev := ih small
      rw [← agree j prev small]
      exact .next prev valid
  apply Bool.eq_iff_iff.mpr
  rw [jumpdests_iff code p a, jumpdests_iff code p b]
  constructor
  · rintro ⟨atA, valid, jump⟩
    exact ⟨fwd atA inside, valid, (agree p atA inside).symm.trans jump⟩
  · rintro ⟨atB, valid, jump⟩
    have atA := back atB inside
    exact ⟨atA, valid, (agree p atA inside).trans jump⟩

end Omegyu.Evm
