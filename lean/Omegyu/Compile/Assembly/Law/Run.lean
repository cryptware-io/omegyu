import Omegyu.Evm.Asm.Law
import Omegyu.Evm.Law.Machine
import Omegyu.Compile.Assembly.Law.Step

/-!
# Runs that end as another run does

A frame of the original is good when no run of it, with any steps, gets
stuck or fails for a short stack (`Good`).  One frame reaches another when,
with enough steps, running the first takes as many steps more as running the
second (`Reach`); a good frame reaches only good frames.  A frame of the
optimised code answers for one of the original (`Claim`) when its run with
`n` steps is not stuck, and whatever it ends with but running out of steps,
the original ends with too, with some steps.  Claims carry back over steps
of the optimised code and over frames the original reaches, and hold for
the same halt and for the same call.

These are facts of runs, which no mutation of the checker reaches.  A
mutation of `Claim` itself, made, seen to be rejected here and undone on
2026-12-13:

| Mutation | Rejected at |
|---|---|
| `Claim` asks for the original's end with as many steps | `claim_next` |
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (World Message Result Outcome answer callDepth)
open Omegyu.Evm.Asm (Frame Program run)

/-- A frame of the original no run of which gets stuck or fails for a short
stack. -/
def Good (P : Program) (depth : Nat) (start : World) (f : Frame) : Prop :=
  ∀ m, ∃ r, run .unbounded P m depth start f = some r ∧ r.outcome ≠ .failed .stackUnderflow

/-- Each terminating run of the first frame leaves a strictly smaller
budget with which the second frame reaches the same result. -/
def Shorter (P : Program) (depth : Nat) (start : World) (f f' : Frame) : Prop :=
  ∀ m r, run .unbounded P m depth start f = some r → r.outcome ≠ .failed .outOfSteps →
    ∃ n < m, run .unbounded P n depth start f' = some r

/-- The runs agree with enough fuel. A nonempty path also shortens
every terminating run, including runs below the agreement threshold. -/
def Reach (P : Program) (depth : Nat) (start : World) (f f' : Frame) : Prop :=
  (∃ k M₀, ∀ M, M₀ ≤ M →
    run .unbounded P (M + k) depth start f = run .unbounded P M depth start f') ∧
  (f = f' ∨ Shorter P depth start f f')

/-- A frame of the optimised code that answers for one of the original with
`n` steps. -/
def Claim (Q P : Program) (depth : Nat) (start : World) (n : Nat) (g f : Frame) : Prop :=
  run .unbounded Q n depth start g ≠ none ∧
    ∀ r, run .unbounded Q n depth start g = some r → r.outcome ≠ .failed .outOfSteps →
      ∃ m, run .unbounded P m depth start f = some r

/-- A run that ends but for running out of steps ends the same with more. -/
theorem run_raise {P : Program} {depth : Nat} {start : World} {f : Frame} {m M : Nat}
    {r : Result} (h : run .unbounded P m depth start f = some r)
    (ne : r.outcome ≠ .failed .outOfSteps) (le : m ≤ M) :
    run .unbounded P M depth start f = some r := by
  rw [Evm.Asm.run_mono le (fun r' h' => by rw [h] at h'; cases h'; exact ne), h]

/-- A call answered with some steps is answered the same with more, but when
its callee runs out of steps. -/
theorem answer_mono {budget : Option Nat} {depth : Nat} {msg : Message} {world : World} {block : Evm.Block}
    {n M : Nat}
    (le : n ≤ M) {e : Except Result (Outcome × World)}
    (h : answer budget depth msg world
      (fun _ => Evm.Frame.run .unbounded n (depth + 1) world (.enter block msg world)) = e)
    (ok : ∀ r, e = .error r → r.outcome ≠ .failed .outOfSteps) :
    answer budget depth msg world
      (fun _ => Evm.Frame.run .unbounded M (depth + 1) world (.enter block msg world)) = e := by
  by_cases shallow : callDepth ≤ depth
  · simpa [answer, shallow] using h
  by_cases code : msg.code.size = 0
  · simpa [answer, shallow, code] using h
  rw [Evm.answer_runs shallow code] at h ⊢
  have ended : (Evm.Frame.run .unbounded n (depth + 1) world (.enter block msg world)).outcome ≠
      .failed .outOfSteps := by
    intro out
    have err : (Evm.Frame.run .unbounded n (depth + 1) world (.enter block msg world)).settle =
        .error (Evm.Frame.run .unbounded n (depth + 1) world (.enter block msg world)) := by
      simp [Result.settle, out, Outcome.exhausted, Evm.Fault.exhausts]
    exact ok _ (h.symm.trans err) out
  rw [Evm.Frame.run_mono le ended, h]

theorem Reach.refl (P : Program) (depth : Nat) (start : World) (f : Frame) :
    Reach P depth start f f :=
  ⟨⟨0, 0, fun _ _ => rfl⟩, .inl rfl⟩

theorem Reach.thenShorter {P : Program} {depth : Nat} {start : World} {f f₁ f₂ : Frame}
    (a : Reach P depth start f f₁) (b : Shorter P depth start f₁ f₂) :
    Shorter P depth start f f₂ := by
  rcases a.2 with rfl | less
  · exact b
  intro m r h ne
  obtain ⟨n, lt, hn⟩ := less m r h ne
  obtain ⟨k, lt', hk⟩ := b n r hn ne
  exact ⟨k, Nat.lt_trans lt' lt, hk⟩

theorem Reach.trans {P : Program} {depth : Nat} {start : World} {f f₁ f₂ : Frame}
    (a : Reach P depth start f f₁) (b : Reach P depth start f₁ f₂) : Reach P depth start f f₂ := by
  constructor
  case right =>
    rcases b.2 with rfl | less
    · exact a.2
    · exact .inr (a.thenShorter less)
  obtain ⟨k₁, M₁, ha⟩ := a.1
  obtain ⟨k₂, M₂, hb⟩ := b.1
  refine ⟨k₂ + k₁, max M₁ M₂, fun M le => ?_⟩
  rw [← Nat.add_assoc, ha (M + k₂) (by omega), hb M (by omega)]

theorem Shorter.next {P : Program} {depth : Nat} {start : World} {f f' : Frame}
    (h : Evm.Asm.step .unbounded P f = .next f') : Shorter P depth start f f' := by
  rintro (_ | m) r hr ne
  · rw [run] at hr
    cases hr
    exact absurd rfl ne
  · exact ⟨m, Nat.lt_succ_self _, by simpa only [run, h] using hr⟩

theorem Reach.next {P : Program} {depth : Nat} {start : World} {f f' : Frame}
    (h : Evm.Asm.step .unbounded P f = .next f') : Reach P depth start f f' :=
  ⟨⟨1, 0, fun M _ => by rw [run, h]⟩, .inr (Shorter.next h)⟩

theorem Reach.call {budget : Option Nat} {P : Program} {depth : Nat} {start : World} {f : Frame} {msg : Message}
    {world : World} {resume : Outcome → World → Frame} {o : Outcome} {w : World} {M₀ : Nat}
    (h : Evm.Asm.step .unbounded P f = .call budget msg world resume)
    (ans : ∀ M, M₀ ≤ M → answer budget depth msg world (fun _ =>
      Evm.Frame.run .unbounded M (depth + 1) world (.enter f.block msg world)) = .ok (o, w)) :
    Reach P depth start f (resume o w) := by
  refine ⟨⟨1, M₀, fun M le => by rw [run, h]; simp only; rw [ans M le]⟩, .inr ?_⟩
  rintro (_ | m) r hr ne
  · rw [run] at hr
    cases hr
    exact absurd rfl ne
  rw [run, h] at hr
  simp only at hr
  cases ha : answer budget depth msg world
      (fun _ => Evm.Frame.run .unbounded m (depth + 1) world (.enter f.block msg world)) with
  | error res =>
    rw [ha] at hr
    cases hr
    have eq := answer_mono (Nat.le_max_left m M₀) ha (fun _ e => by cases e; exact ne)
    rw [ans _ (Nat.le_max_right _ _)] at eq
    cases eq
  | ok ow =>
    have eq := answer_mono (Nat.le_max_left m M₀) ha (fun _ e => by cases e)
    rw [ans _ (Nat.le_max_right _ _)] at eq
    cases eq
    rw [ha] at hr
    exact ⟨m, Nat.lt_succ_self _, hr⟩

/-- A good frame reaches only good frames. -/
theorem Good.reach {P : Program} {depth : Nat} {start : World} {f f' : Frame}
    (g : Good P depth start f) (r : Reach P depth start f f') : Good P depth start f' := by
  intro m
  obtain ⟨k, M₀, h⟩ := r.1
  obtain ⟨res, hres, ne⟩ := g (max m M₀ + k)
  rw [h _ (Nat.le_max_right _ _)] at hres
  cases hm : run .unbounded P m depth start f' with
  | none =>
    rw [Evm.Asm.run_mono (Nat.le_max_left m M₀) (fun r h' => by rw [hm] at h'; cases h'),
      hm] at hres
    cases hres
  | some r =>
    refine ⟨r, rfl, ?_⟩
    by_cases out : r.outcome = .failed .outOfSteps
    · rw [out]; simp
    · rw [run_raise hm out (Nat.le_max_left m M₀)] at hres
      cases hres
      exact ne

/-- A good frame is not stuck and does not fail for a short stack. -/
theorem Good.not_bad {P : Program} {depth : Nat} {start : World} {f : Frame}
    (g : Good P depth start f) : ¬ Bad P f := by
  obtain ⟨r, h, ne⟩ := g 1
  rintro (stuck | under)
  · rw [run, stuck] at h
    cases h
  · rw [run, under] at h
    cases h
    exact ne rfl

theorem claim_zero (Q P : Program) (depth : Nat) (start : World) (g f : Frame) :
    Claim Q P depth start 0 g f := by
  refine ⟨by simp [run], fun r h ne => ?_⟩
  simp only [run, Option.some.injEq] at h
  subst h
  exact absurd rfl ne

theorem claim_next {Q P : Program} {depth : Nat} {start : World} {n : Nat} {g g' f : Frame}
    (h : Evm.Asm.step .unbounded Q g = .next g') (c : Claim Q P depth start n g' f) :
    Claim Q P depth start (n + 1) g f := by
  simp only [Claim, run, h]
  exact c

theorem claim_reach {Q P : Program} {depth : Nat} {start : World} {n : Nat} {g f f' : Frame}
    (r : Reach P depth start f f') (c : Claim Q P depth start n g f') :
    Claim Q P depth start n g f := by
  refine ⟨c.1, fun res h ne => ?_⟩
  obtain ⟨m, hm⟩ := c.2 res h ne
  obtain ⟨k, M₀, hr⟩ := r.1
  exact ⟨max m M₀ + k, by rw [hr _ (Nat.le_max_right _ _), run_raise hm ne (Nat.le_max_left _ _)]⟩

theorem claim_halt {Q P : Program} {depth : Nat} {start : World} {n : Nat} {g f : Frame}
    {out : Outcome} (hq : Evm.Asm.step .unbounded Q g = .halt out)
    (hp : Evm.Asm.step .unbounded P f = .halt out) (world : g.world = f.world) :
    Claim Q P depth start (n + 1) g f := by
  refine ⟨?_, fun r h _ => ⟨1, ?_⟩⟩
  · simp only [run, hq]
    cases out <;> simp
  · simp only [run, hq] at h
    simp only [run, hp]
    cases out <;> simp_all

theorem claim_call {budget : Option Nat} {Q P : Program} {depth : Nat} {start : World} {n : Nat} {g f : Frame}
    {msg : Message} {world : World} {rq rp : Outcome → World → Frame}
    (hq : Evm.Asm.step .unbounded Q g = .call budget msg world rq)
    (hp : Evm.Asm.step .unbounded P f = .call budget msg world rp) (block : g.block = f.block)
    (c : ∀ o w, Reach P depth start f (rp o w) → Claim Q P depth start n (rq o w) (rp o w)) :
    Claim Q P depth start (n + 1) g f := by
  have step : run .unbounded Q (n + 1) depth start g =
      match answer budget depth msg world
        (fun _ => Evm.Frame.run .unbounded n (depth + 1) world (.enter g.block msg world)) with
      | .ok (o, w) => run .unbounded Q n depth start (rq o w)
      | .error r => some ⟨r.outcome, start⟩ := by
    rw [run, hq]
    rfl
  cases ha : answer budget depth msg world
    (fun _ => Evm.Frame.run .unbounded n (depth + 1) world (.enter g.block msg world)) with
  | ok ow =>
    obtain ⟨o, w⟩ := ow
    rw [ha] at step
    rw [block] at ha
    have reach : Reach P depth start f (rp o w) :=
      Reach.call hp fun M le => answer_mono le ha (fun r e => by cases e)
    have cl := claim_reach reach (c o w reach)
    simp only [Claim, step]
    exact cl
  | error r =>
    rw [ha] at step
    rw [block] at ha
    refine ⟨by rw [step]; simp, fun res h ne => ⟨n + 1, ?_⟩⟩
    rw [step] at h
    cases h
    have same := answer_mono (Nat.le_refl n) ha (fun r' e => by cases e; exact ne)
    rw [run, hp]
    simp only
    rw [same]

/-- In the backward direction we consider every finite budget for the
optimised run. In the forward direction we require a complete run whenever
the original finishes. Both directions use the same symbolic execution. -/
inductive Horizon where
  | finite (fuel : Nat)
  | complete

def Horizon.more : Horizon → Horizon
  | .finite n => .finite (n + 1)
  | .complete => .complete

def Horizon.Within : Horizon → Horizon → Prop
  | .finite n, .finite m => n ≤ m
  | .complete, .complete => True
  | _, _ => False

theorem Horizon.refl (n : Horizon) : n.Within n := by
  cases n <;> simp [Within]

theorem Horizon.lower {n m : Horizon} (h : n.more.Within m) : n.Within m := by
  cases n <;> cases m <;> simp [Within, more] at * <;> omega

theorem Horizon.cases' (n : Horizon) : n = .finite 0 ∨ ∃ k : Horizon, n = k.more := by
  rcases n with (_ | n) | _
  · exact .inl rfl
  · exact .inr ⟨.finite n, rfl⟩
  · exact .inr ⟨.complete, rfl⟩

def Simulates (Q P : Program) (depth : Nat) (start : World) : Horizon → Frame → Frame → Prop
  | .finite n, g, f => Claim Q P depth start n g f
  | .complete, g, f =>
    ∀ m r, run .unbounded P m depth start f = some r → r.outcome ≠ .failed .outOfSteps →
      ∃ n, run .unbounded Q n depth start g = some r

theorem sim_next {Q P : Program} {depth : Nat} {start : World} {n : Horizon} {g g' f : Frame}
    (h : Evm.Asm.step .unbounded Q g = .next g') (c : Simulates Q P depth start n g' f) :
    Simulates Q P depth start n.more g f := by
  cases n with
  | finite n => exact claim_next h c
  | complete =>
    intro m r hr ne
    obtain ⟨k, hk⟩ := c m r hr ne
    exact ⟨k + 1, by simp only [run, h, hk]⟩

theorem sim_reach {Q P : Program} {depth : Nat} {start : World} {n : Horizon} {g f f' : Frame}
    (r : Reach P depth start f f') (c : Simulates Q P depth start n g f') :
    Simulates Q P depth start n g f := by
  cases n with
  | finite n => exact claim_reach r c
  | complete =>
    rcases r.2 with rfl | less
    · exact c
    intro m res h ne
    obtain ⟨k, _, hk⟩ := less m res h ne
    exact c k res hk ne

theorem sim_halt {Q P : Program} {depth : Nat} {start : World} {n : Horizon} {g f : Frame}
    {out : Outcome} (hq : Evm.Asm.step .unbounded Q g = .halt out)
    (hp : Evm.Asm.step .unbounded P f = .halt out) (world : g.world = f.world) :
    Simulates Q P depth start n.more g f := by
  cases n with
  | finite n => exact claim_halt hq hp world
  | complete =>
    rintro (_ | m) r hr ne
    · rw [run] at hr
      cases hr
      exact absurd rfl ne
    exact (claim_halt (depth := depth) (start := start) (n := m) hp hq world.symm).2 r hr ne

theorem sim_call {budget : Option Nat} {Q P : Program} {depth : Nat} {start : World} {n : Horizon} {g f : Frame}
    {msg : Message} {world : World} {rq rp : Outcome → World → Frame}
    (hq : Evm.Asm.step .unbounded Q g = .call budget msg world rq)
    (hp : Evm.Asm.step .unbounded P f = .call budget msg world rp) (block : g.block = f.block)
    (c : ∀ o w, Reach P depth start f (rp o w) →
      Simulates Q P depth start n (rq o w) (rp o w)) :
    Simulates Q P depth start n.more g f := by
  cases n with
  | finite n => exact claim_call hq hp block c
  | complete =>
    rintro (_ | m) r hr ne
    · rw [run] at hr
      cases hr
      exact absurd rfl ne
    rw [run, hp] at hr
    simp only at hr
    cases ha : answer budget depth msg world
        (fun _ => Evm.Frame.run .unbounded m (depth + 1) world (.enter f.block msg world)) with
    | error res =>
      refine ⟨m + 1, ?_⟩
      rw [run, hq]
      simp only [block, ha] at hr ⊢
      exact hr
    | ok ow =>
      obtain ⟨o, w⟩ := ow
      rw [ha] at hr
      have ans := fun M (le : m ≤ M) => answer_mono le ha (fun _ e => by cases e)
      obtain ⟨k, hk⟩ := c o w (Reach.call hp ans) m r hr ne
      refine ⟨max m k + 1, ?_⟩
      rw [run, hq]
      simp only [block, ans _ (Nat.le_max_left m k)]
      exact run_raise hk ne (Nat.le_max_right m k)

end Omegyu.Compile.Assembly.Check
