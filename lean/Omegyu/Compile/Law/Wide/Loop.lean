import Omegyu.Compile.Law.Wide.Join

/-!
# Loops

`repeated` builds an IR loop whose body continues with the next state. A
loop keeps an invariant of its turn count and state when each turn does
(`turns_invariant`); code built by `repeated` then continues to what
follows the loop with a state that keeps it at the last count
(`repeated_continues`).
-/

namespace Omegyu.Compile.Wide

/-- Turns of a loop keep an invariant of the count and the state when each
turn continues with a state that keeps it one count later. -/
theorem turns_invariant {turn : U256 → List U256 → Ir.Target → Ir.Machine → Ir.Outcome}
    {after : Ir.Target} {m : Ir.Machine} {N : Nat} (I : Nat → List U256 → Prop)
    (step : ∀ t, t < N → ∀ (vals : List U256) (next : Ir.Target), I t vals →
      ∃ vals', I (t + 1) vals' ∧ turn (BitVec.ofNat 256 t) vals next m = next vals' m) :
    ∀ (n i : Nat) (vals : List U256), i + n = N → I i vals →
      ∃ vals', I N vals' ∧ Ir.turns turn after n i vals m = after vals' m
  | 0, i, vals, h, hI => ⟨vals, by rw [Nat.add_zero] at h; exact h ▸ hI, rfl⟩
  | n + 1, i, vals, h, hI => by
    obtain ⟨vals', hI', run⟩ := step i (by omega) vals (Ir.turns turn after n (i + 1)) hI
    obtain ⟨vals'', hN, run'⟩ := turns_invariant I step n (i + 1) vals' (by omega) hI'
    exact ⟨vals'', hN, by rw [Ir.turns, run, run']⟩

/-- Code that continues to `continue_` with the words a state built for the
purpose grows. -/
theorem Continues.next_grows {g g' : Lowering} {code : Ir.Code} {c : Ir.Context}
    {s : Ir.Scope} {m : Ir.Machine} {P : List U256 → Prop}
    (h : Continues (fun next => pure (.continue_ next)) id g g' code c s m P) : Grows g g' := by
  obtain ⟨a, g₁, k, g₂, ρ, grows₁, built, grows₂, -⟩ := h
  obtain ⟨-, rfl⟩ := pure_ok built
  exact grows₁.trans grows₂

/-- Code that continues to `continue_` runs as the scope's next turn. -/
theorem Continues.next_runs {g g' : Lowering} {code : Ir.Code} {c : Ir.Context}
    {s : Ir.Scope} {m : Ir.Machine} {P : List U256 → Prop}
    (h : Continues (fun next => pure (.continue_ next)) id g g' code c s m P) :
    ∃ vals, P vals ∧ code.run c s m = s.next vals m := by
  obtain ⟨a, g₁, k, g₂, ρ, -, built, -, -, -, holds, runs⟩ := h
  obtain ⟨rfl, -⟩ := pure_ok built
  exact ⟨_, holds, runs⟩

/-- Code that `repeated` built continues to what follows the loop with a
state that keeps an invariant at the loop's count, when the initial state
keeps it at 0 and each turn, run from a state that keeps it at a count below
the loop's, continues with a state that keeps it one count later. The turn
is built once, after the loop's index and state variables. -/
theorem repeated_continues {count : Ir.Expr} {init : List Ir.Expr}
    {turn : Ir.Expr → List Ir.Expr → Use → LowerM Ir.Code} {use : Use}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {N : Nat} (I : Nat → List U256 → Prop)
    (h : (repeated count init turn use).run g = .ok (code, g'))
    (hN : (count.eval c s.vars).toNat = N) (pos : 0 < N)
    (start : I 0 (init.map (·.eval c s.vars)))
    (len : ∀ t vals, I t vals → vals.length = init.length)
    (body : ∀ k g₂,
      (turn (.var g.nextVar) ((List.range' (g.nextVar + 1) init.length).map .var)
        (fun next => pure (.continue_ next))).run
          { g with nextVar := g.nextVar + 1 + init.length } = .ok (k, g₂) →
      ∀ t, t < N → ∀ (s' : Ir.Scope) (vals : List U256), I t vals →
        (∀ v, v < g.nextVar → s'.vars v = s.vars v) →
        (List.range' (g.nextVar + 1) init.length).map s'.vars = vals →
        Continues (fun next => pure (.continue_ next)) id
          { g with nextVar := g.nextVar + 1 + init.length } g₂ k c s' m (I (t + 1))) :
    Continues use id g g' code c s m (I N) := by
  unfold repeated at h
  obtain ⟨index, g₁, hi, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := freshVar_ok hi
  obtain ⟨state, g₂, hs, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := freshVars_ok _ hs
  obtain ⟨k, g₃, hk, h⟩ := bind_ok h
  obtain ⟨after, g₄, ha, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  have each := body k g₃ hk
  let states : List Ir.Var := List.range' (g.nextVar + 1) init.length
  have agree : ∀ (i : U256) (vals : List U256), ∀ v, v < g.nextVar →
      ((s.vars.set g.nextVar i).bind states vals) v = s.vars v := by
    intro i vals v hv
    rw [bind_below _ states vals v fun u hu =>
      Nat.lt_of_lt_of_le hv (Nat.le_of_succ_le (List.mem_range'_1.1 hu).1)]
    simp only [Ir.Vars.set]
    rw [ite_eq_right fun e => Nat.ne_of_lt hv e]
  have back : ∀ (i : U256) (vals : List U256), vals.length = init.length →
      states.map ((s.vars.set g.nextVar i).bind states vals) = vals :=
    fun i vals hl => bind_range' _ _ _ vals hl
  have grows : Grows { g with nextVar := g.nextVar + 1 + init.length } g₃ :=
    (each 0 pos { s with vars := (s.vars.set g.nextVar 0).bind states _ } _ start
      (agree 0 _) (back 0 _ (by rw [List.length_map]))).next_grows
  obtain ⟨vals, hI, runs⟩ := turns_invariant (m := m) I (N := N)
    (turn := fun i values next m =>
      k.run c { s with vars := (s.vars.set g.nextVar i).bind states values, next } m)
    (by
      intro t ht vals next hI
      exact (each t ht _ vals hI (agree _ vals) (back _ vals (len t vals hI))).next_runs)
    N 0 _ (Nat.zero_add N) start
  refine ⟨states.map .var, g₃, after, g', s.vars.bind states vals,
    (Grows.var g (1 + init.length)).trans (by rw [Nat.add_assoc] at grows; exact grows), ha,
    Grows.refl g', ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (by simpa [id] using he)
    exact Reads.var (Nat.lt_of_lt_of_le (List.mem_range'_1.1 hv).2 grows.1)
  · intro v hv
    exact bind_below _ states vals v fun u hu =>
      Nat.lt_of_lt_of_le hv (Nat.le_of_succ_le (List.mem_range'_1.1 hu).1)
  · simp only [id, List.map_map]
    have := bind_range' s.vars (g.nextVar + 1) init.length vals (len N vals hI)
    rw [show ((·.eval c (s.vars.bind states vals)) ∘ Ir.Expr.var) =
      (s.vars.bind states vals) from rfl, this]
    exact hI
  · show Ir.turns _ _ ((count.eval c s.vars).toNat) 0 (init.map (·.eval c s.vars)) m = _
    rw [hN]
    exact runs

/-- Code that continues to a use of some of the leaves it gives continues to
those leaves. -/
theorem Continues.restrict {use : Use} {f : List Ir.Expr → List Ir.Expr}
    {F : List U256 → List U256} {g g' : Lowering} {code : Ir.Code} {c : Ir.Context}
    {s : Ir.Scope} {m : Ir.Machine} {P : List U256 → Prop}
    (hf : ∀ a ρ, (f a).map (·.eval c ρ) = F (a.map (·.eval c ρ)))
    (hr : ∀ a n, (∀ e ∈ a, Reads n e) → ∀ e ∈ f a, Reads n e)
    (h : Continues (fun a => use (f a)) id g g' code c s m fun ws => P (F ws)) :
    Continues use id g g' code c s m P := by
  obtain ⟨a, g₁, k, g₂, ρ, grows₁, built, grows₂, reads, agree, holds, runs⟩ := h
  refine ⟨f a, g₁, k, g₂, ρ, grows₁, built, grows₂, hr a _ reads, agree, ?_, runs⟩
  simp only [id] at holds ⊢
  rw [hf]
  exact holds

end Omegyu.Compile.Wide
