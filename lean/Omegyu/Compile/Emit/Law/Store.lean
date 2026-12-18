import Omegyu.Compile.Emit.Law.Bytes

/-!
# Writes of memory

`walk_mstore` and `walk_mstore8` prove `WalkOk` for the writes of a word and
of a byte.  A write that touches a guarded cell is `.touched`; any other
writes the same bytes at the same offset in the frame's memory as in the
machine's, outside the cells, which keep their words.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `mstore8` is checked as `MSTORE` | `walk_mstore8_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

theorem mstore8_plan (msg : Message) (block : Block) (s : Scene) (a v : U256) :
    Op.mstore8.plan msg block s [a, v] =
      .reach [(a.toNat, 1)] fun _ =>
        .next [] { s with memory := s.memory.write a.toNat ⟨#[UInt8.ofNat v.toNat]⟩ } := by
  simp only [Op.plan, Memory.range]
  rfl

theorem walk_mstore_inv {p : Prog} {ctx : Ctx} {offset value : Ir.Expr} {rest : Ir.Code}
    {S : Sym} {recs : List Record} (h : walk p ctx (.mstore offset value rest) S = .ok recs) :
    ∃ S1 ns S2, nums p.cert.runtimeSize S [offset, value] = .ok (S1, ns) ∧
      effect p S1 .mstore ns = .ok S2 ∧ walk p ctx rest S2 = .ok recs := by
  rw [walk] at h
  obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
  obtain ⟨S2, he, h⟩ := bind_eq_ok h
  exact ⟨S1, ns, S2, hns, he, h⟩

theorem walk_mstore8_inv {p : Prog} {ctx : Ctx} {offset value : Ir.Expr} {rest : Ir.Code}
    {S : Sym} {recs : List Record} (h : walk p ctx (.mstore8 offset value rest) S = .ok recs) :
    ∃ S1 ns S2, nums p.cert.runtimeSize S [offset, value] = .ok (S1, ns) ∧
      effect p S1 .mstore8 ns = .ok S2 ∧ walk p ctx rest S2 = .ok recs := by
  rw [walk] at h
  obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
  obtain ⟨S2, he, h⟩ := bind_eq_ok h
  exact ⟨S1, ns, S2, hns, he, h⟩

namespace Setting

/-- A write of a word: the machine of intermediate code writes it too,
unless it touches a cell. -/
theorem walk_mstore {E : Setting} (ok : E.Ok) {ctx : Ctx} {offset value : Ir.Expr}
    {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record} (h : walk E.prog ctx (.mstore offset value rest) S = .ok recs) :
    E.WalkOk ctx (.mstore offset value rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ns, S2, hns, he, hw⟩ := walk_mstore_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ :=
    nums_sound ok [offset, value] hns rel.models rel.wf rel.vars
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, _, _, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound ok he (rel.retable ext1)
  have vals : ns.map ν3 = [offset.eval E.c s.vars, value.eval E.c s.vars] :=
    (List.map_congr_left fun n mem => ext3.value (lt1 n mem)).trans val1
  have agree : Agree ν ν3 S.table.size := ext1.agree.trans ext3.agree ext1.grows
  have le : S.table.size ≤ S3.table.size := Nat.le_trans ext1.grows ext3.grows
  have restBelow : ∀ e ∈ rest3, e.Below S3.table.size := fun e mem =>
    rel3.below e (by rw [stack3]; exact List.mem_append_right _ mem)
  rw [vals] at args3
  by_cases hit : Ir.Cells.hit E.c.cells (offset.eval E.c s.vars).toNat 32 = true
  · left
    simp only [Ir.Code.run, hit, ↓reduceIte]
  · have miss : Ir.Cells.hit E.c.cells (offset.eval E.c s.vars).toNat 32 = false := by
      simpa using hit
    have run : (Ir.Code.mstore offset value rest).run E.c s m =
        rest.run E.c s
          { m with
            memory := m.memory.write (offset.eval E.c s.vars).toNat
              (value.eval E.c s.vars).toBytes } := by
      simp only [Ir.Code.run, miss, Bool.false_eq_true, ↓reduceIte]
      rfl
    have plan := mstore_plan f3.msg f3.block f3.toScene (offset.eval E.c s.vars)
      (value.eval E.c s.vars)
    have step := step_operate atom3 rfl args3 (words_word _) plan
    rw [run]
    exact (ih _ _ hw).apply (r3.trans (Reaches.step step))
      (rel3.rewrite ok rest3 (S3.pc + 1) restBelow (by rw [U256.size_toBytes]; exact miss)
        (Memory.view_write _ _ _) rfl rfl rfl rfl (by simp [rel3.pc]) rfl)
      agree le sc recOk

/-- A write of a byte: the machine of intermediate code writes it too,
unless it touches a cell. -/
theorem walk_mstore8 {E : Setting} (ok : E.Ok) {ctx : Ctx} {offset value : Ir.Expr}
    {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.mstore8 offset value rest) S = .ok recs) :
    E.WalkOk ctx (.mstore8 offset value rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ns, S2, hns, he, hw⟩ := walk_mstore8_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ :=
    nums_sound ok [offset, value] hns rel.models rel.wf rel.vars
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, _, _, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound ok he (rel.retable ext1)
  have vals : ns.map ν3 = [offset.eval E.c s.vars, value.eval E.c s.vars] :=
    (List.map_congr_left fun n mem => ext3.value (lt1 n mem)).trans val1
  have agree : Agree ν ν3 S.table.size := ext1.agree.trans ext3.agree ext1.grows
  have le : S.table.size ≤ S3.table.size := Nat.le_trans ext1.grows ext3.grows
  have restBelow : ∀ e ∈ rest3, e.Below S3.table.size := fun e mem =>
    rel3.below e (by rw [stack3]; exact List.mem_append_right _ mem)
  rw [vals] at args3
  by_cases hit : Ir.Cells.hit E.c.cells (offset.eval E.c s.vars).toNat 1 = true
  · left
    simp only [Ir.Code.run, hit, ↓reduceIte]
  · have miss : Ir.Cells.hit E.c.cells (offset.eval E.c s.vars).toNat 1 = false := by
      simpa using hit
    have run : (Ir.Code.mstore8 offset value rest).run E.c s m =
        rest.run E.c s
          { m with
            memory := m.memory.write (offset.eval E.c s.vars).toNat
              ⟨#[UInt8.ofNat (value.eval E.c s.vars).toNat]⟩ } := by
      simp only [Ir.Code.run, miss, Bool.false_eq_true, ↓reduceIte]
    have plan := mstore8_plan f3.msg f3.block f3.toScene (offset.eval E.c s.vars)
      (value.eval E.c s.vars)
    have step := step_operate atom3 rfl args3 (words_word _) plan
    rw [run]
    exact (ih _ _ hw).apply (r3.trans (Reaches.step step))
      (rel3.rewrite ok rest3 (S3.pc + 1) restBelow miss (Memory.view_write _ _ _) rfl rfl rfl rfl
        (by simp [rel3.pc]) rfl)
      agree le sc recOk

end Setting

end Omegyu.Compile.Emit.Check
