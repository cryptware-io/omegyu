/-!
# Inductive invariants

Choose a state, an event type and a transition relation. An event can
have several possible outcomes. A proof covers every allowed outcome.
Use `Unit` for an unlabelled relation.

With passing controls, the following changes failed at the named proofs.

| Change | Rejecting proof |
| --- | --- |
| Start with the property at an unrelated state | `Invariant.after` |
| Allow any initial state to justify the start | `Invariant.holds` |
| Use the left certificate twice | `Invariant.and` |
| Reverse the observed step | `Invariant.pullback` |
| Reverse the second system's step | `Invariant.sync` |
| Keep the original ghost value | `track_iff` |
| Seed the history from the final state | `Invariant.history` |
| Record only steps that leave the state unchanged | `Run.record` |
| Reverse the erased run | `Run.erase` |
-/

namespace Omegyu

universe u v w x y z

structure TransitionSystem (S : Type u) (E : Type v) where
  initial : S → Prop
  step : S → E → S → Prop

namespace TransitionSystem

variable {S : Type u} {E : Type v} {T : Type w} {F : Type x}
  {X : Type y} {A : Type z} {M : TransitionSystem S E} {N : TransitionSystem T F}
  {P Q : S → Prop} {s t : S} {events : List E}

/-- A finite execution. Every event starts from the preceding result. -/
inductive Run (M : TransitionSystem S E) : S → List E → S → Prop where
  | nil (s : S) : Run M s [] s
  | cons {s : S} {e : E} {t : S} {es : List E} {u : S}
      (head : M.step s e t) (tail : Run M t es u) : Run M s (e :: es) u

/-- The two obligations for proving a property at every reachable state. -/
structure Invariant (M : TransitionSystem S E) (P : S → Prop) : Prop where
  initial : ∀ s, M.initial s → P s
  preserve : ∀ s e t, M.step s e t → P s → P t

/-- Resume a proof from any checkpoint satisfying the invariant. -/
theorem Invariant.after (proof : M.Invariant P) (start : P s) (run : M.Run s events t) : P t := by
  induction run with
  | nil => exact start
  | cons head _ ih => exact ih (proof.preserve _ _ _ head start)

/-- Apply to any finite prefix, including the empty prefix. -/
theorem Invariant.holds (proof : M.Invariant P) (start : M.initial s) (run : M.Run s events t) :
    P t :=
  proof.after (proof.initial _ start) run

theorem Invariant.and (left : M.Invariant P) (right : M.Invariant Q) :
    M.Invariant (fun s => P s ∧ Q s) where
  initial s init := ⟨left.initial s init, right.initial s init⟩
  preserve s e t next prior :=
    ⟨left.preserve s e t next prior.1, right.preserve s e t next prior.2⟩

/-- Transfer a proof along an observation. Each concrete transition
must correspond to a transition allowed by the observed system. -/
theorem Invariant.pullback (proof : M.Invariant P) (observe : T → S)
    (start : ∀ s, N.initial s → M.initial (observe s))
    (map : ∀ s e t, N.step s e t → ∃ a, M.step (observe s) a (observe t)) :
    N.Invariant (fun s => P (observe s)) where
  initial s init := proof.initial _ (start s init)
  preserve s e t next prior := by
    obtain ⟨a, allowed⟩ := map s e t next
    exact proof.preserve _ a _ allowed prior

/-- Two observations of one state and one event. Both systems must
agree on the same transition, including the resulting state. -/
def sync (M : TransitionSystem S E) (N : TransitionSystem T F)
    (left : X → S) (right : X → T) (first : A → E) (second : A → F) : TransitionSystem X A where
  initial s := M.initial (left s) ∧ N.initial (right s)
  step s e t := M.step (left s) (first e) (left t) ∧ N.step (right s) (second e) (right t)

theorem Invariant.sync {R : T → Prop} (p : M.Invariant P) (q : N.Invariant R)
    (left : X → S) (right : X → T) (first : A → E) (second : A → F) :
    (M.sync N left right first second).Invariant (fun s => P (left s) ∧ R (right s)) :=
  (p.pullback (N := M.sync N left right first second) left
    (fun _ h => h.1) (fun _ e _ h => ⟨first e, h.1⟩)).and
    (q.pullback right (fun _ h => h.2) (fun _ e _ h => ⟨second e, h.2⟩))

/-- Add proof-only state. Its value is determined by the initial state and
event history. It cannot enable or prevent a transition. -/
def track (M : TransitionSystem S E) (seed : S → T) (update : T → E → T) :
    TransitionSystem (S × T) E where
  initial s := M.initial s.1 ∧ s.2 = seed s.1
  step s e t := M.step s.1 e t.1 ∧ t.2 = update s.2 e

/-- Erasing ghost state gives the original executions. Conversely every
execution lifts with exactly the ghost value computed by folding its events. -/
theorem track_iff (seed : S → T) (update : T → E → T) (g h : T) :
    (M.track seed update).Run (s, g) events (t, h) ↔
      M.Run s events t ∧ h = events.foldl update g := by
  induction events generalizing s g with
  | nil =>
    constructor
    · intro run
      cases run
      exact ⟨.nil _, rfl⟩
    · rintro ⟨run, rfl⟩
      cases run
      exact .nil _
  | cons e es ih =>
    constructor
    · intro run
      cases run with
      | @cons _ _ mid _ _ head tail =>
        obtain ⟨step, eq⟩ := head
        obtain ⟨rest, last⟩ := (ih (s := mid.1) mid.2).mp tail
        exact ⟨.cons step rest, by rw [last, eq]; rfl⟩
    · rintro ⟨run, last⟩
      cases run with
      | cons head tail =>
        exact .cons (t := (_, update g e)) ⟨head, rfl⟩ ((ih _).mpr ⟨tail, last⟩)

/-- Prove a history-dependent property using only an ordinary run. -/
theorem Invariant.history {seed : S → T} {update : T → E → T} {R : S × T → Prop}
    (proof : (M.track seed update).Invariant R) (start : M.initial s)
    (run : M.Run s events t) : R (t, events.foldl update (seed s)) :=
  proof.holds ⟨start, rfl⟩ ((track_iff seed update _ _).mpr ⟨run, rfl⟩)

/-- Include a measurement of the actual before and after states in an
event. This lets a ghost update use facts absent from the original label. -/
def record (M : TransitionSystem S E) (measure : S → E → S → T) : TransitionSystem S (E × T) where
  initial := M.initial
  step s e t := M.step s e.1 t ∧ e.2 = measure s e.1 t

theorem Run.record (run : M.Run s events t) (measure : S → E → S → T) :
    ∃ log, (M.record measure).Run s log t ∧ log.map Prod.fst = events := by
  induction run with
  | nil => exact ⟨[], .nil _, rfl⟩
  | cons head _ ih =>
    obtain ⟨log, rest, rfl⟩ := ih
    exact ⟨(_, measure _ _ _) :: log, .cons ⟨head, rfl⟩ rest, rfl⟩

theorem Run.erase {measure : S → E → S → T} {log : List (E × T)}
    (run : (M.record measure).Run s log t) : M.Run s (log.map Prod.fst) t := by
  induction run with
  | nil => exact .nil _
  | cons head _ ih => exact .cons head.1 ih

end TransitionSystem
end Omegyu
