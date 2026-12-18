import Omegyu.Ir.Avoids
import Omegyu.Ir.Law.Free

/-!
# Code does no worse where what it reaches does no worse

Code run in a scope whose join points, loop, procedures and end of a
procedure refine another's refines its run in the other
(`Code.run_mono`); so does code run with no cell guarded against its run
with cells guarded (`Code.run_refines`).  Refinement is equality where no
cell is guarded, so the laws of passes that remove accesses are stated
once, for both.

Mutations of `Semantics.lean`, each made, seen to be rejected here and
undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| a load reads zero where cells are guarded | `run_refines`, case `mload` |
| a loop whose end touched guarded cells fails instead | `turns_refines` |
-/

namespace Omegyu.Ir

namespace Outcome.Refines

variable {guard : Option Cells}

theorem refl (guard : Option Cells) (o : Outcome) : Outcome.Refines guard o o := .inl rfl

theorem trans {a b o : Outcome} (ab : Outcome.Refines guard a b)
    (bo : Outcome.Refines guard b o) : Outcome.Refines guard a o := by
  rcases ab with rfl | ⟨on, rfl⟩
  · exact bo
  · rcases bo with rfl | ⟨_, rfl⟩ <;> exact .inr ⟨on, rfl⟩

/-- Refinement where no cell is guarded is equality. -/
theorem eq_of_none {o' o : Outcome} (h : Outcome.Refines none o' o) : o' = o := by
  rcases h with h | ⟨on, _⟩
  · exact h
  · cases on

/-- Refinement in a context that guards no cell is equality. -/
theorem eq_of_unguarded {c : Context} (unguarded : c.cells = none) {o' o : Outcome}
    (h : Outcome.Refines c.cells o' o) : o' = o := by
  rw [unguarded] at h
  exact h.eq_of_none

/-- An outcome refines one that did not touch guarded cells only by being
it. -/
theorem eq_of_untouched {o' o : Outcome} (h : Outcome.Refines guard o' o)
    (untouched : o ≠ .touched) : o' = o := by
  rcases h with h | ⟨_, touched⟩
  · exact h
  · exact absurd touched untouched

/-- Code after a check that may touch guarded cells does no worse when the
check is the same and the code after it does no worse. -/
theorem ite {p : Prop} {_ : Decidable p} {a' a b' b : Outcome}
    (yes : Outcome.Refines guard a' a) (no : Outcome.Refines guard b' b) :
    Outcome.Refines guard (if p then a' else b') (if p then a else b) := by
  by_cases hp : p
  · simp only [hp, ite_true]; exact yes
  · simp only [hp, ite_false]; exact no

/-- An access refines one that touches whatever cells it touches. -/
theorem guarded {b' b : Bool} {o' o : Outcome} (stronger : b' = true → b = true)
    (on : b = true → guard.isSome = true) (h : b = false → Outcome.Refines guard o' o) :
    Outcome.Refines guard (if b' = true then .touched else o')
      (if b = true then .touched else o) := by
  cases hb : b
  · have : b' = false := by cases hb' : b' <;> simp_all
    simp only [this, Bool.false_eq_true, ite_false]
    exact h hb
  · simp only [ite_true]
    exact .inr ⟨on hb, rfl⟩

/-- Anything refines an access that may touch guarded cells, when it
refines the code after the access. -/
theorem access {b : Bool} {o' o : Outcome} (on : b = true → guard.isSome = true)
    (h : b = false → Outcome.Refines guard o' o) :
    Outcome.Refines guard o' (if b = true then .touched else o) := by
  cases hb : b
  · simp only [Bool.false_eq_true, ite_false]
    exact h hb
  · simp only [ite_true]
    exact .inr ⟨on hb, rfl⟩

end Outcome.Refines

/-- Only guarded cells are touched. -/
theorem Cells.isSome_of_hit {cells : Option Cells} {offset size : Nat}
    (hit : Cells.hit cells offset size = true) : cells.isSome = true := by
  cases cells
  · simp [Cells.hit] at hit
  · rfl

/-- Cells guarded as the context does, or not at all, are touched only
where the context's are. -/
private theorem hit_weaker {c : Context} {guard : Option Cells}
    (weaker : guard = none ∨ guard = c.cells) {offset size : Nat} :
    Cells.hit guard offset size = true → Cells.hit c.cells offset size = true := by
  rcases weaker with rfl | rfl
  · simp [Cells.hit]
  · exact id

private theorem hits_weaker {c : Context} {guard : Option Cells}
    (weaker : guard = none ∨ guard = c.cells) {a b size : Nat} :
    (Cells.hit guard a size || Cells.hit guard b size) = true →
      (Cells.hit c.cells a size || Cells.hit c.cells b size) = true := by
  simp only [Bool.or_eq_true]
  exact Or.imp (hit_weaker weaker) (hit_weaker weaker)

/-- Only guarded cells are touched, by a copy too. -/
theorem Cells.isSome_of_hits {cells : Option Cells} {a b size : Nat} :
    (Cells.hit cells a size || Cells.hit cells b size) = true → cells.isSome = true := by
  simp only [Bool.or_eq_true]
  rintro (h | h) <;> exact Cells.isSome_of_hit h

/-- An expression reads no cell. -/
theorem Expr.eval_cells (c : Context) (guard : Option Cells) (ρ : Vars) (e : Expr) :
    e.eval { c with cells := guard } ρ = e.eval c ρ := by
  induction e with
  | lit | var => rfl
  | env e => cases e <;> rfl
  | input op x ih => cases op <;> simp only [Expr.eval, ih, Input.eval]
  | un op x ih => simp only [Expr.eval, ih]
  | bin op x y ihx ihy => simp only [Expr.eval, ihx, ihy]
  | tern op x y z ihx ihy ihz => simp only [Expr.eval, ihx, ihy, ihz]

/-- What another account does with a call reads no cell. -/
theorem Machine.called_cells (m : Machine) (c : Context) (guard : Option Cells) :
    m.called { c with cells := guard } = m.called c :=
  rfl

theorem Target.Refines.refl (guard : Option Cells) (t : Target) : Target.Refines guard t t :=
  fun _ _ => .refl _ _

namespace Scope

variable {guard : Option Cells} {s' s : Scope}

/-- A lawful scope refines itself. -/
theorem Lawful.refines (lawful : s.Lawful guard) : Scope.Refines guard s s :=
  ⟨rfl, fun _ => .refl _ _, .refl _ _, lawful, .refl _ _⟩

/-- Every scope is lawful where no cell is guarded. -/
theorem lawful_none (s : Scope) : s.Lawful none := fun _ _ back' back same m => by
  have : back' = back := funext fun args => funext fun m => (same args m).eq_of_none
  subst this
  exact .refl _ _

/-- Every scope is lawful in a context that guards no cell. -/
theorem lawful_unguarded {c : Context} (unguarded : c.cells = none) (s : Scope) :
    s.Lawful c.cells := by
  rw [unguarded]
  exact lawful_none s

/-- The scope code starts in is lawful. -/
theorem lawful_empty (guard : Option Cells) : ({} : Scope).Lawful guard :=
  fun _ _ _ _ _ _ => .refl _ _

namespace Refines

theorem vars_eq (rel : Scope.Refines guard s' s) {ρ' ρ : Vars} (same : ρ' = ρ) :
    Scope.Refines guard { s' with vars := ρ' } { s with vars := ρ } :=
  ⟨same, rel.joins, rel.next, rel.procs, rel.back⟩

theorem loop (rel : Scope.Refines guard s' s) (ρ : Vars) {n' n : Target}
    (next : Target.Refines guard n' n) :
    Scope.Refines guard { s' with vars := ρ, next := n' } { s with vars := ρ, next := n } :=
  ⟨rfl, rel.joins, next, rel.procs, rel.back⟩

theorem join (rel : Scope.Refines guard s' s) (j : Join) {t' t : Target}
    (target : Target.Refines guard t' t) :
    Scope.Refines guard { s' with joins := fun i => if i = j then t' else s'.joins i }
      { s with joins := fun i => if i = j then t else s.joins i } := by
  refine ⟨rel.vars, fun i => ?_, rel.next, rel.procs, rel.back⟩
  by_cases h : i = j
  · simp only [h, ite_true]; exact target
  · simp only [h, ite_false]; exact rel.joins i

theorem proc (rel : Scope.Refines guard s' s) (p : Proc) {r' r : Routine}
    (routine : Routine.Refines guard r' r) :
    Scope.Refines guard { s' with procs := fun q => if q = p then r' else s'.procs q }
      { s with procs := fun q => if q = p then r else s.procs q } := by
  refine ⟨rel.vars, rel.joins, rel.next, fun q => ?_, rel.back⟩
  by_cases h : q = p
  · simp only [h, ite_true]; exact routine
  · simp only [h, ite_false]; exact rel.procs q

end Refines
end Scope

/-- A loop whose turns and end refine another's refines it. -/
theorem turns_refines {guard : Option Cells}
    {turn' turn : U256 → List U256 → Target → Machine → Outcome} {after' after : Target}
    (turned : ∀ i values next' next, Target.Refines guard next' next →
      ∀ m, Outcome.Refines guard (turn' i values next' m) (turn i values next m))
    (ended : Target.Refines guard after' after) :
    ∀ n i, Target.Refines guard (turns turn' after' n i) (turns turn after n i)
  | 0, _ => ended
  | n + 1, i => fun values m => turned _ values _ _ (turns_refines turned ended n (i + 1)) m

namespace Code

/-- Code run in a scope that refines another, with the cells the context
guards or none, refines its run in the other. -/
theorem run_refines (c : Context) {guard : Option Cells} (weaker : guard = none ∨ guard = c.cells)
    (code : Code) {s' s : Scope} (rel : Scope.Refines c.cells s' s) (m : Machine) :
    Outcome.Refines c.cells (code.run { c with cells := guard } s' m) (code.run c s m) := by
  induction code generalizing s' s m with
  | let_ _ _ rest ih | sload _ _ _ rest ih | returndatasize _ rest ih | alloc _ _ rest ih
  | extcodesize _ _ rest ih | balance _ _ rest ih =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact ih (rel.vars_eq rfl) _
  | sstore _ _ _ rest ih =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact ih rel _
  | mload _ _ rest ih | keccak _ _ _ rest ih =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact .guarded (hit_weaker weaker) Cells.isSome_of_hit fun _ => ih (rel.vars_eq rfl) m
  | mstore _ _ rest ih | mstore8 _ _ rest ih | calldatacopy _ _ _ rest ih
  | codecopy _ _ _ rest ih | log _ _ _ rest ih =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact .guarded (hit_weaker weaker) Cells.isSome_of_hit fun _ => ih rel _
  | mcopy _ _ _ rest ih =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact .guarded (hits_weaker weaker) Cells.isSome_of_hits fun _ => ih rel _
  | returndatacopy _ _ _ rest ih =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact .ite (.refl _ _)
      (.guarded (hit_weaker weaker) Cells.isSome_of_hit fun _ => ih rel _)
  | create _ _ _ _ salt rest ih =>
    cases salt <;> simp only [run, Expr.eval_cells, rel.vars, Option.map] <;>
      exact .ite (.refl _ _)
        (.guarded (hit_weaker weaker) Cells.isSome_of_hit fun _ => ih (rel.vars_eq rfl) _)
  | call _ _ _ _ _ _ _ _ rest ih =>
    simp only [run, Expr.eval_cells, rel.vars, Machine.called_cells]
    exact .guarded (hit_weaker weaker) Cells.isSome_of_hit fun _ =>
      .guarded (hit_weaker weaker) Cells.isSome_of_hit fun _ => ih (rel.vars_eq rfl) _
  | branch _ _ _ ihn ihz =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact .ite (ihn rel m) (ihz rel m)
  | join j params body scope ihb ihs =>
    simp only [run]
    exact ihs (rel.join j fun args m => ihb (rel.vars_eq (by rw [rel.vars])) m) m
  | jump j args =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact rel.joins j _ m
  | loop _ index state _ body after ihb iha =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact turns_refines
      (fun i values _ _ next m => ihb (rel.loop ((s.vars.set index i).bind state values) next) m)
      (fun values m => iha (rel.vars_eq (ρ := s.vars.bind state values) rfl) m) _ _ _ m
  | continue_ _ =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact rel.next _ m
  | proc p params body scope ihb ihs =>
    simp only [run]
    refine ihs (rel.proc p fun args back' back same m => ihb ?_ m) m
    exact ⟨rfl, fun _ => .refl _ _, .refl _ _, rel.procs, same⟩
  | invoke p _ _ rest ih =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact rel.procs p _ _ _ (fun _ m => ih (rel.vars_eq rfl) m) m
  | yield _ =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact rel.back _ m
  | ret _ _ | revert _ _ =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact .guarded (hit_weaker weaker) Cells.isSome_of_hit fun _ => .refl _ _
  | limit =>
    simp only [run, Expr.eval_cells, rel.vars]
    exact .refl _ _
  | stop | panic | bubble | deploy => exact .refl _ _

/-- Code run in a scope that refines another refines its run there. -/
theorem run_mono (c : Context) (code : Code) {s' s : Scope} (rel : Scope.Refines c.cells s' s)
    (m : Machine) : Outcome.Refines c.cells (code.run c s' m) (code.run c s m) :=
  run_refines c (.inr rfl) code rel m

/-- A procedure's body, run with lawful procedures, refines its run given
code after it that the code after the first run refines. -/
theorem run_routine (c : Context) (code : Code) {procs : Proc → Routine}
    (lawful : ∀ p, Routine.Refines c.cells (procs p) (procs p)) (ρ : Vars) {back' back : Target}
    (same : Target.Refines c.cells back' back) (m : Machine) :
    Outcome.Refines c.cells (code.run c { vars := ρ, procs, back := back' } m)
      (code.run c { vars := ρ, procs, back } m) :=
  run_mono (s' := { vars := ρ, procs, back := back' }) (s := { vars := ρ, procs, back }) c code
    ⟨rfl, fun _ => .refl _ _, .refl _ _, lawful, same⟩ m

end Code
end Omegyu.Ir
