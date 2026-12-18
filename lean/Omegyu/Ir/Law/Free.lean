import Omegyu.Ir.Free
import Omegyu.Ir.Semantics

/-!
# Code reads its free variables only

An expression has the same value, and code does the same, in two scopes
that agree on its free variables.

A mutation of `Free.lean`, made, seen to be rejected here and undone on
2026-12-12:

| Mutation | Rejected at |
|---|---|
| an invocation reads its arguments only, not what the code after it reads | `run_agree`, case `invoke` |
-/

namespace Omegyu.Ir

namespace Expr

/-- An expression has the same value under variables that agree on the
ones it reads. -/
theorem eval_congr (c : Context) {ρ ρ' : Vars} (e : Expr)
    (agree : ∀ v ∈ e.free, ρ v = ρ' v) : e.eval c ρ = e.eval c ρ' := by
  induction e with
  | lit | env => rfl
  | var v => exact agree v (List.mem_singleton_self v)
  | input op x ih | un op x ih => simp only [eval, ih agree]
  | bin op x y ihx ihy =>
    simp only [free, List.forall_mem_append] at agree
    simp only [eval, ihx agree.1, ihy agree.2]
  | tern op x y z ihx ihy ihz =>
    simp only [free, List.forall_mem_append, and_assoc] at agree
    simp only [eval, ihx agree.1, ihy agree.2.1, ihz agree.2.2]

end Expr

/-- Expressions have the same values under variables that agree on the ones they read. -/
theorem frees_congr (c : Context) {ρ ρ' : Vars} (es : List Expr)
    (agree : ∀ v ∈ frees es, ρ v = ρ' v) : es.map (Expr.eval c ρ) = es.map (Expr.eval c ρ') :=
  List.map_congr_left fun e he =>
    Expr.eval_congr c e fun v hv => agree v (List.mem_flatMap.2 ⟨e, he, hv⟩)

/-- A variable is unbound in a list when it is in the list and not bound. -/
theorem mem_unbound {u : Var} {bound vs : List Var} :
    u ∈ unbound bound vs ↔ u ∈ vs ∧ u ∉ bound := by
  simp [unbound]

private theorem mem_unbound_cons {u v : Var} {vs fv : List Var}
    (h : u ∈ unbound [v] (unbound vs fv)) : u ∈ unbound (v :: vs) fv := by
  simp only [mem_unbound, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
  exact ⟨h.1.1, h.2, h.1.2⟩

/-- Variables set alike agree on what they agreed on besides the one set. -/
theorem Vars.agree_set {ρ ρ' : Vars} {v : Var} (w : U256) {fv : List Var}
    (agree : ∀ u ∈ unbound [v] fv, ρ u = ρ' u) : ∀ u ∈ fv, ρ.set v w u = ρ'.set v w u := by
  intro u hu
  unfold Vars.set
  split
  · rfl
  · exact agree u (mem_unbound.2 ⟨hu, by simpa⟩)

private theorem Vars.bind_at {ρ ρ' : Vars} {u : Var} (ps : List Var) (ws : List U256)
    (h : u ∉ ps → ρ u = ρ' u) : ρ.bind ps ws u = ρ'.bind ps ws u := by
  induction ps generalizing ρ ρ' ws with
  | nil => exact h List.not_mem_nil
  | cons p ps ih =>
    refine ih ws.tail fun hu => ?_
    unfold Vars.set
    split
    · rfl
    · exact h (by simp_all)

/-- Variables bound alike agree on what they agreed on besides the parameters. -/
theorem Vars.agree_bind {ρ ρ' : Vars} (ps : List Var) (ws : List U256) {fv : List Var}
    (agree : ∀ u ∈ unbound ps fv, ρ u = ρ' u) : ∀ u ∈ fv, ρ.bind ps ws u = ρ'.bind ps ws u :=
  fun _ hu => Vars.bind_at ps ws fun hp => agree _ (mem_unbound.2 ⟨hu, hp⟩)

/-- An access that may touch guarded cells ends alike when the code after
it does. -/
theorem Outcome.touched_congr {p : Prop} {_ : Decidable p} {o o' : Outcome} (h : o = o') :
    (if p then Outcome.touched else o) = (if p then .touched else o') :=
  h ▸ rfl

/-- An access of no byte touches no cell. -/
theorem Cells.hit_zero (cells : Option Cells) (offset : Nat) :
    Cells.hit cells offset 0 = false := by
  cases cells <;> simp [Cells.hit] <;> omega

namespace Code

private theorem run_agree (c : Context) (code : Code) (ρ ρ' : Vars) (J : Join → Target)
    (N : Target) (P : Proc → Routine) (B : Target) (agree : ∀ v ∈ code.free, ρ v = ρ' v)
    (m : Machine) : code.run c ⟨ρ, J, N, P, B⟩ m = code.run c ⟨ρ', J, N, P, B⟩ m := by
  induction code generalizing ρ ρ' J N P m with
  | let_ v e rest ih =>
    simp only [free, List.forall_mem_append] at agree
    simp only [run, Expr.eval_congr c e agree.1]
    exact ih _ _ J N P (Vars.agree_set _ agree.2) m
  | sload v region key rest ih =>
    simp only [free, List.forall_mem_append] at agree
    simp only [run, Expr.eval_congr c key agree.1]
    exact ih _ _ J N P (Vars.agree_set _ agree.2) m
  | sstore region key value rest ih =>
    simp only [free, List.forall_mem_append, and_assoc] at agree
    simp only [run, Expr.eval_congr c key agree.1, Expr.eval_congr c value agree.2.1]
    exact ih _ _ J N P agree.2.2 _
  | mload v offset rest ih =>
    simp only [free, List.forall_mem_append] at agree
    simp only [run, Expr.eval_congr c offset agree.1]
    exact Outcome.touched_congr (ih _ _ J N P (Vars.agree_set _ agree.2) m)
  | mstore offset value rest ih | mstore8 offset value rest ih =>
    simp only [free, List.forall_mem_append, and_assoc] at agree
    simp only [run, Expr.eval_congr c offset agree.1, Expr.eval_congr c value agree.2.1]
    exact Outcome.touched_congr (ih _ _ J N P agree.2.2 _)
  | mcopy target source size rest ih | calldatacopy target source size rest ih
  | codecopy target source size rest ih =>
    simp only [free, List.forall_mem_append, and_assoc] at agree
    simp only [run, Expr.eval_congr c target agree.1, Expr.eval_congr c source agree.2.1,
      Expr.eval_congr c size agree.2.2.1]
    exact Outcome.touched_congr (ih _ _ J N P agree.2.2.2 _)
  | returndatacopy target source size rest ih =>
    simp only [free, List.forall_mem_append, and_assoc] at agree
    simp only [run, Expr.eval_congr c target agree.1, Expr.eval_congr c source agree.2.1,
      Expr.eval_congr c size agree.2.2.1]
    split
    · rfl
    · exact Outcome.touched_congr (ih _ _ J N P agree.2.2.2 _)
  | returndatasize v rest ih =>
    simp only [free] at agree
    simp only [run]
    exact ih _ _ J N P (Vars.agree_set _ agree) m
  | alloc v size rest ih =>
    simp only [free, List.forall_mem_append] at agree
    simp only [run, Expr.eval_congr c size agree.1]
    exact ih _ _ J N P (Vars.agree_set _ agree.2) _
  | keccak v offset size rest ih =>
    simp only [free, List.forall_mem_append, and_assoc] at agree
    simp only [run, Expr.eval_congr c offset agree.1, Expr.eval_congr c size agree.2.1]
    exact Outcome.touched_congr (ih _ _ J N P (Vars.agree_set _ agree.2.2) m)
  | log topics offset size rest ih =>
    simp only [free, List.forall_mem_append, and_assoc] at agree
    simp only [run, frees_congr c topics agree.1, Expr.eval_congr c offset agree.2.1,
      Expr.eval_congr c size agree.2.2.1]
    exact Outcome.touched_congr (ih _ _ J N P agree.2.2.2 _)
  | create v value offset size salt rest ih =>
    simp only [free, List.forall_mem_append, and_assoc] at agree
    have same := frees_congr c salt.toList agree.2.2.2.1
    simp only [run, Expr.eval_congr c value agree.1, Expr.eval_congr c offset agree.2.1,
      Expr.eval_congr c size agree.2.2.1]
    split
    · rfl
    apply Outcome.touched_congr
    cases salt with
    | none => exact ih _ _ J N P (Vars.agree_set _ agree.2.2.2.2) _
    | some x =>
      simp only [Option.toList, List.map_cons, List.cons.injEq] at same
      simp only [Option.map, same.1]
      exact ih _ _ J N P (Vars.agree_set _ agree.2.2.2.2) _
  | call ok kind target value offset size out outSize rest ih =>
    simp only [free, List.forall_mem_append, and_assoc] at agree
    simp only [run, Expr.eval_congr c target agree.1, Expr.eval_congr c value agree.2.1,
      Expr.eval_congr c offset agree.2.2.1, Expr.eval_congr c size agree.2.2.2.1,
      Expr.eval_congr c out agree.2.2.2.2.1, Expr.eval_congr c outSize agree.2.2.2.2.2.1]
    refine Outcome.touched_congr ?_
    split
    · rfl
    · exact ih _ _ J N P (Vars.agree_set _ agree.2.2.2.2.2.2) _
  | extcodesize v account rest ih | balance v account rest ih =>
    simp only [free, List.forall_mem_append] at agree
    simp only [run, Expr.eval_congr c account agree.1]
    exact ih _ _ J N P (Vars.agree_set _ agree.2) m
  | branch condition nonzero zero ihn ihz =>
    simp only [free, List.forall_mem_append, and_assoc] at agree
    simp only [run, Expr.eval_congr c condition agree.1]
    split
    · exact ihn _ _ J N P agree.2.1 m
    · exact ihz _ _ J N P agree.2.2 m
  | join j params body scope ihb ihs =>
    simp only [free, List.forall_mem_append] at agree
    have hb : ∀ args m,
        body.run c ⟨ρ.bind params args, J, N, P, B⟩ m =
          body.run c ⟨ρ'.bind params args, J, N, P, B⟩ m :=
      fun args m => ihb _ _ J N P (Vars.agree_bind params args agree.1) m
    simp only [run, hb]
    exact ihs _ _ _ N P agree.2 m
  | jump j args =>
    simp only [free] at agree
    simp only [run, frees_congr c args agree]
  | loop count index state init body after ihb iha =>
    simp only [free, List.forall_mem_append, and_assoc] at agree
    have hb : ∀ i values next m,
        body.run c ⟨(ρ.set index i).bind state values, J, next, P, B⟩ m =
          body.run c ⟨(ρ'.set index i).bind state values, J, next, P, B⟩ m :=
      fun i values next m => ihb _ _ J next P (Vars.agree_bind state values
        (Vars.agree_set i fun u hu => agree.2.2.1 u (mem_unbound_cons hu))) m
    have ha : ∀ values m,
        after.run c ⟨ρ.bind state values, J, N, P, B⟩ m =
          after.run c ⟨ρ'.bind state values, J, N, P, B⟩ m :=
      fun values m => iha _ _ J N P (Vars.agree_bind state values agree.2.2.2) m
    simp only [run, hb, ha, Expr.eval_congr c count agree.1, frees_congr c init agree.2.1]
  | continue_ state =>
    simp only [free] at agree
    simp only [run, frees_congr c state agree]
  | proc p params body scope _ ihs =>
    simp only [free] at agree
    simp only [run]
    exact ihs _ _ J N _ agree m
  | invoke p args results rest ih =>
    simp only [free, List.forall_mem_append] at agree
    have hr : ∀ values m,
        rest.run c ⟨ρ.bind results values, J, N, P, B⟩ m =
          rest.run c ⟨ρ'.bind results values, J, N, P, B⟩ m :=
      fun values m => ih _ _ J N P (Vars.agree_bind results values agree.2) m
    simp only [run, hr, frees_congr c args agree.1]
  | yield results =>
    simp only [free] at agree
    simp only [run, frees_congr c results agree]
  | ret offset size | revert offset size | limit _ offset size =>
    simp only [free, List.forall_mem_append] at agree
    simp only [run, Expr.eval_congr c offset agree.1, Expr.eval_congr c size agree.2]
  | stop | panic | bubble | deploy => rfl

/-- Code does the same in two scopes with the same join points, loop,
procedures and end of a procedure that agree on the variables it reads. -/
theorem run_congr (c : Context) (code : Code) {s s' : Scope}
    (agree : ∀ v ∈ code.free, s.vars v = s'.vars v) (joins : s.joins = s'.joins)
    (next : s.next = s'.next) (procs : s.procs = s'.procs) (back : s.back = s'.back)
    (m : Machine) : code.run c s m = code.run c s' m := by
  obtain ⟨ρ, J, N, P, B⟩ := s
  obtain ⟨ρ', J', N', P', B'⟩ := s'
  dsimp only at agree joins next procs back
  subst joins next procs back
  exact run_agree c code ρ ρ' J N P B agree m

/-- Setting a variable that code does not read does not change what it does. -/
theorem run_set_unread (c : Context) (code : Code) {v : Var} (w : U256)
    (unread : v ∉ code.free) (s : Scope) (m : Machine) :
    code.run c { s with vars := s.vars.set v w } m = code.run c s m :=
  run_congr c code (s := { s with vars := s.vars.set v w }) (s' := s)
    (fun u hu => by
      have other : u ≠ v := fun same => unread (same ▸ hu)
      simp [Vars.set, other]) rfl rfl rfl rfl m

end Code
end Omegyu.Ir
