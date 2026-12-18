import Omegyu.Compile.Emit.Law.Walk

/-!
# The walk's control: bindings, branches and jumps

For each kind of code, an inversion lemma (`walk_*_inv`) states what a walk
that succeeds found, and a soundness lemma (`walk_*`) proves `WalkOk` from
it, given `WalkOk` for the walks of the code inside.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13 (an inversion lemma states what its soundness lemma uses):

| Mutation | Rejected at |
|---|---|
| a jump does not check that the counter is the heap | `walk_jump_inv` |
| `let_` binds the variable to another node | `walk_let_inv` |
| a branch ignores how often its condition is negated | `walk_branch_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

theorem walk_jump_inv {p : Prog} {ctx : Ctx} {j : Ir.Join} {args : List Ir.Expr} {S : Sym}
    {recs : List Record} (h : walk p ctx (.jump j args) S = .ok recs) :
    ∃ l S1 ns S2 to rest, ctx.joins.lookup j = some l ∧
      nums p.cert.runtimeSize S args = .ok (S1, ns) ∧ advance p false p.fuel S1 = .ok S2 ∧
      p.atoms[S2.pc]? = some (.op .jump) ∧ S2.stack = .label to :: rest ∧
      ns.length = l.params ∧ rest.take l.params = ns.reverse.map .word ∧ S2.counter = S2.heap ∧
      recs = [{ id := l.id, label := to, stack := rest, cells := S2.cells, heap := S2.heap }] := by
  rw [walk] at h
  split at h
  · rename_i l get
    obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
    obtain ⟨S2, hadv, h⟩ := bind_eq_ok h
    simp only at h
    split at h
    · rename_i atom
      split at h
      · rename_i to rest shape
        split at h
        · rename_i fits
          split at h
          · rename_i same
            cases h
            simp only [Bool.and_eq_true, beq_iff_eq] at atom fits same
            exact ⟨l, S1, ns, S2, to, rest, get, hns, hadv, atom, shape, fits.1, fits.2, same,
              rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

namespace Setting

/-- A jump to a join point: it lands as the join point's obligation says. -/
theorem walk_jump {E : Setting} (ok : E.Ok) {ctx : Ctx} {j : Ir.Join} {args : List Ir.Expr}
    {S : Sym} {recs : List Record} (h : walk E.prog ctx (.jump j args) S = .ok recs) :
    E.WalkOk ctx (.jump j args) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨l, S1, ns, S2, to, rest, get, hns, hadv, atom, shape, _, top, same, rfl⟩ :=
    walk_jump_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := nums_sound ok args hns rel.models rel.wf rel.vars
  obtain ⟨ν2, f2, r2, rel2, ext2, _, _⟩ := advance_sound ok false _ hadv (rel.retable ext1)
  obtain ⟨pc, target, good⟩ := recOk _ List.mem_cons_self
  have stack : f2.stack = .label to :: (rest.map (Entry.val ν2 back) ++ hidden.stack) := by
    rw [rel2.stack, shape]; rfl
  have step : Asm.step .unbounded E.program f2 =
      .next { f2 with pc, stack := rest.map (Entry.val ν2 back) ++ hidden.stack } := by
    simp only [Asm.step, program_atom rel2.pc atom, stack, Asm.Frame.jump, target_eq ok target]
    rfl
  have lands : E.Lands back hidden
      { id := l.id, label := to, stack := rest, cells := S2.cells, heap := S2.heap } pc ν2
      { f2 with pc, stack := rest.map (Entry.val ν2 back) ++ hidden.stack } m :=
    { pc := rfl, stack := rfl, under := rel2.under
      counter := by rw [← same]; exact rel2.counter
      heap := rel2.heap
      cells := fun o n mem => ⟨(rel2.cells o n mem).1, (rel2.cells o n mem).2.2⟩
      base := rel2.base.reframe rfl rfl rfl }
  have sim := good ν2 _ m (ext1.agree.trans ext2.agree ext1.grows) lands
  obtain ⟨_, joins⟩ := sc.joins j l get
  rw [joins] at sim
  simp only at sim
  rw [argsOf_words top] at sim
  have values : ns.map ν2 = ns.map ν1 :=
    List.map_congr_left fun n mem => ext2.value (lt1 n mem)
  rw [values, val1] at sim
  exact r2.sim ((Reaches.step step).sim sim)

theorem walk_let_inv {p : Prog} {ctx : Ctx} {v : Ir.Var} {e : Ir.Expr} {rest : Ir.Code}
    {S : Sym} {recs : List Record} (h : walk p ctx (.let_ v e rest) S = .ok recs) :
    ∃ S1 n, num p.cert.runtimeSize S e = .ok (S1, n) ∧
      walk p ctx rest (S1.bind v n) = .ok recs := by
  rw [walk] at h
  obtain ⟨⟨S1, n⟩, he, h⟩ := bind_eq_ok h
  exact ⟨S1, n, he, h⟩

/-- A variable bound to an expression's node. -/
theorem walk_let {E : Setting} (ok : E.Ok) {ctx : Ctx} {v : Ir.Var} {e : Ir.Expr}
    {rest : Ir.Code} (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record} (h : walk E.prog ctx (.let_ v e rest) S = .ok recs) :
    E.WalkOk ctx (.let_ v e rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, n, he, hw⟩ := walk_let_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := num_sound ok e he rel.models rel.wf rel.vars
  have rel1 := (rel.retable ext1).revars (S' := ({ S with table := t1 }).bind v n)
    (vars' := s.vars.set v (ν1 n)) rfl ((VarsOk.retable (E := E) rel.vars ext1).bind lt1)
  rw [val1] at rel1
  exact (ih _ _ hw).apply (s := { s with vars := s.vars.set v (e.eval E.c s.vars) })
    (Reaches.refl _ _) rel1 ext1.agree ext1.grows (sc.revars _) recOk

theorem walk_branch_inv {p : Prog} {ctx : Ctx} {condition : Ir.Expr} {nonzero zero : Ir.Code}
    {S : Sym} {recs : List Record} (h : walk p ctx (.branch condition nonzero zero) S = .ok recs) :
    ∃ S1 c S2 l n rest taken a b wN wZ, num p.cert.runtimeSize S condition = .ok (S1, c) ∧
      advance p false p.fuel S1 = .ok S2 ∧ p.atoms[S2.pc]? = some (.op .jumpi) ∧
      S2.stack = .label l :: .word n :: rest ∧ p.target l = some taken ∧
      (S2.table.truth S2.table.size n).2 = (S2.table.truth S2.table.size c).2 ∧
      (wN, wZ) = (if (S2.table.truth S2.table.size n).1 == (S2.table.truth S2.table.size c).1
          then (taken, S2.pc + 1) else (S2.pc + 1, taken)) ∧
      walk p ctx nonzero { S2 with stack := rest, pc := wN } = .ok a ∧
      walk p ctx zero { S2 with stack := rest, pc := wZ } = .ok b ∧ recs = a ++ b := by
  rw [walk] at h
  obtain ⟨⟨S1, c⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨S2, hadv, h⟩ := bind_eq_ok h
  simp only at h
  split at h
  · rename_i atom
    split at h
    · rename_i l n rest shape
      split at h
      · rename_i taken target
        split at h
        · rename_i same
          obtain ⟨a, ha, h⟩ := bind_eq_ok h
          obtain ⟨b, hb, h⟩ := bind_eq_ok h
          cases h
          simp only [beq_iff_eq] at atom same
          refine ⟨S1, c, S2, l, n, rest, taken, a, b, _, _, hc, hadv, atom, shape, target, same,
            rfl, ha, hb, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- A branch: the assembly jumps, or not, to where the walk took the code
that intermediate code runs. -/
theorem walk_branch {E : Setting} (ok : E.Ok) {ctx : Ctx} {condition : Ir.Expr}
    {nonzero zero : Ir.Code}
    (ih1 : ∀ S recs, walk E.prog ctx nonzero S = .ok recs → E.WalkOk ctx nonzero S recs)
    (ih2 : ∀ S recs, walk E.prog ctx zero S = .ok recs → E.WalkOk ctx zero S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.branch condition nonzero zero) S = .ok recs) :
    E.WalkOk ctx (.branch condition nonzero zero) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, c, S2, l, n, rest, taken, a, b, wN, wZ, hc, hadv, atom, shape, target, same, ws,
    ha, hb, rfl⟩ := walk_branch_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := num_sound ok condition hc rel.models rel.wf rel.vars
  obtain ⟨ν2, f2, r2, rel2, ext2, _, _⟩ := advance_sound ok false _ hadv (rel.retable ext1)
  have stack : f2.stack =
      .label l :: .word (ν2 n) :: (rest.map (Entry.val ν2 back) ++ hidden.stack) := by
    rw [rel2.stack, shape]; rfl
  have restBelow : ∀ e ∈ rest, e.Below S2.table.size := fun e mem =>
    rel2.below e (by rw [shape]; simp [mem])
  have cval : ν2 c = condition.eval E.c s.vars := (ext2.value lt1).trans val1
  have agree : Agree ν ν2 S.table.size := ext1.agree.trans ext2.agree ext1.grows
  have le : S.table.size ≤ S2.table.size := Nat.le_trans ext1.grows ext2.grows
  -- Where the assembly goes from the `JUMPI`, and that it is where the walk went.
  let go (pc : Nat) : Asm.Frame :=
    { f2 with pc, stack := rest.map (Entry.val ν2 back) ++ hidden.stack }
  have relAt : ∀ pc, E.Rel { S2 with stack := rest, pc } ν2 back hidden (go pc) m s.vars :=
    fun pc => rel2.moved rest pc restBelow rfl rfl rfl rfl rfl rfl rfl
  have zeroStep : ν2 n = 0 → Asm.step .unbounded E.program f2 = .next (go (S2.pc + 1)) := by
    intro zero
    rw [← rel2.pc]
    simp only [Asm.step, program_atom rel2.pc atom, stack, zero]
    rfl
  have takenStep : ν2 n ≠ 0 → Asm.step .unbounded E.program f2 = .next (go taken) := by
    intro nz
    simp only [Asm.step, program_atom rel2.pc atom, stack, nz, ↓reduceIte, Asm.Frame.jump,
      target_eq ok target]
    rfl
  have truthN := Table.truth_zero rel2.models S2.table.size n
  have truthC := Table.truth_zero rel2.models S2.table.size c
  rw [same] at truthN
  have recA : ∀ r ∈ a, E.RecOk back hidden T ν S.table.size r := fun r mem =>
    recOk r (List.mem_append_left _ mem)
  have recB : ∀ r ∈ b, E.RecOk back hidden T ν S.table.size r := fun r mem =>
    recOk r (List.mem_append_right _ mem)
  simp only [Ir.Code.run]
  by_cases nz : condition.eval E.c s.vars ≠ 0
  · simp only [nz, ↓reduceIte, ne_eq, not_false_eq_true]
    have hN : (if (S2.table.truth S2.table.size n).1 == (S2.table.truth S2.table.size c).1
        then ν2 n ≠ 0 else ν2 n = 0) := by
      rw [← cval] at nz
      split <;> rename_i eqn <;> simp only [beq_iff_eq] at eqn <;>
        (revert truthN truthC; split <;> split <;> simp_all)
    split at ws <;> rename_i eqn <;> simp only [Prod.mk.injEq] at ws <;>
      obtain ⟨e1, e2⟩ := ws <;> rw [e1] at ha <;> simp only [eqn, ↓reduceIte] at hN
    · exact (ih1 _ _ ha).apply (r2.trans (Reaches.step (takenStep hN))) (relAt taken) agree le sc
        recA
    · exact (ih1 _ _ ha).apply (r2.trans (Reaches.step (zeroStep hN))) (relAt (S2.pc + 1))
        agree le sc recA
  · simp only [nz, ↓reduceIte]
    simp only [ne_eq, Decidable.not_not] at nz
    have hN : (if (S2.table.truth S2.table.size n).1 == (S2.table.truth S2.table.size c).1
        then ν2 n = 0 else ν2 n ≠ 0) := by
      rw [← cval] at nz
      split <;> rename_i eqn <;> simp only [beq_iff_eq] at eqn <;>
        (revert truthN truthC; split <;> split <;> simp_all)
    split at ws <;> rename_i eqn <;> simp only [Prod.mk.injEq] at ws <;>
      obtain ⟨e1, e2⟩ := ws <;> rw [e2] at hb <;> simp only [eqn, ↓reduceIte] at hN
    · exact (ih2 _ _ hb).apply (r2.trans (Reaches.step (zeroStep hN))) (relAt (S2.pc + 1))
        agree le sc recB
    · exact (ih2 _ _ hb).apply (r2.trans (Reaches.step (takenStep hN))) (relAt taken) agree le sc
        recB

end Setting

end Omegyu.Compile.Emit.Check
