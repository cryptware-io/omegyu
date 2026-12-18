import Omegyu.Compile.Emit.Law.Bytes

/-!
# Copies into memory

`walk_calldatacopy`, `walk_codecopy`, `walk_returndatacopy` and `walk_mcopy`
prove `WalkOk` for the copies into memory.  A copy that touches a guarded
cell is `.touched`; any other writes, in the frame's memory as in the
machine's, the same bytes at the same offset outside the cells: those of
the call data, the code, the data the last call returned or memory itself,
read past their end as zeros.  A copy of returned data past its end fails
in both, an end `Ends` allows.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `calldatacopy`'s operands are checked as `[source, target, size]` | `walk_calldatacopy_inv` |
| `mcopy`'s operands are checked as `[source, target, size]` | `walk_mcopy_inv` |
| `returndatacopy` is checked as `CALLDATACOPY` | `walk_returndatacopy_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

theorem padded_size (b : ByteArray) (s n : Nat) : (Ir.padded b s n).size = n := by
  simp only [Ir.padded, ByteArray.size, Array.size_ofFn]

/-- Bytes of a source copied as the machine places them, as intermediate
code writes them. -/
theorem view_copy (mem : Memory) (source : ByteArray) (a b n : U256) :
    (mem.write (Memory.range a n).1
        (ByteArray.slicePadded source b.toNat (Memory.range a n).2)).view =
      mem.view.write a.toNat (Ir.padded source b.toNat n.toNat) := by
  rw [Memory.view_write, slicePadded_eq_padded]
  exact range_write _ a n (fun k => Ir.padded source b.toNat k) (padded_size _ _)

theorem range_ne {a n : U256} (h : n ≠ 0) : Memory.range a n = (a.toNat, n.toNat) := by
  unfold Memory.range
  rw [ite_eq_right_iff.mpr (fun z => absurd z h)]

theorem calldatacopy_plan (msg : Message) (block : Block) (s : Scene) (a b n : U256) :
    Op.calldatacopy.plan msg block s [a, b, n] =
      .reach [Memory.range a n] fun _ =>
        .next [] { s with
          memory := s.memory.write (Memory.range a n).1
            (ByteArray.slicePadded msg.data b.toNat (Memory.range a n).2) } := rfl

theorem codecopy_plan (msg : Message) (block : Block) (s : Scene) (a b n : U256) :
    Op.codecopy.plan msg block s [a, b, n] =
      .reach [Memory.range a n] fun _ =>
        .next [] { s with
          memory := s.memory.write (Memory.range a n).1
            (ByteArray.slicePadded msg.code b.toNat (Memory.range a n).2) } := rfl

theorem returndatacopy_plan (msg : Message) (block : Block) (s : Scene) (a b n : U256) :
    Op.returndatacopy.plan msg block s [a, b, n] =
      if b.toNat + n.toNat > s.returndata.size then .fault .returnDataBounds
      else
        .reach [Memory.range a n] fun _ =>
          .next [] { s with
            memory := s.memory.write (Memory.range a n).1
              (ByteArray.slicePadded s.returndata b.toNat (Memory.range a n).2) } := rfl

theorem mcopy_plan (msg : Message) (block : Block) (s : Scene) (a b n : U256) :
    Op.mcopy.plan msg block s [a, b, n] =
      .reach [Memory.range b n, Memory.range a n] fun _ =>
        if n = 0 then .next [] s
        else
          let source := Memory.range b n
          let expanded := s.memory.touch source.1 source.2
          .next [] { s with
            memory := expanded.write (Memory.range a n).1 (expanded.read source.1 source.2) } := rfl

/-- The three operands of a copy. -/
theorem walk_copy_inv {p : Prog} {ctx : Ctx} {target source size : Ir.Expr} {rest : Ir.Code}
    {S : Sym} {recs : List Record} {o : Op} {code : Ir.Code}
    (shape : ∀ S, walk p ctx code S = (do
      let (S, ns) ← nums p.cert.runtimeSize S [target, source, size]
      walk p ctx rest (← effect p S o ns)))
    (h : walk p ctx code S = .ok recs) :
    ∃ S1 ns S2, nums p.cert.runtimeSize S [target, source, size] = .ok (S1, ns) ∧
      effect p S1 o ns = .ok S2 ∧ walk p ctx rest S2 = .ok recs := by
  rw [shape] at h
  obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
  obtain ⟨S2, he, h⟩ := bind_eq_ok h
  exact ⟨S1, ns, S2, hns, he, h⟩

theorem walk_calldatacopy_inv {p : Prog} {ctx : Ctx} {target source size : Ir.Expr}
    {rest : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.calldatacopy target source size rest) S = .ok recs) :
    ∃ S1 ns S2, nums p.cert.runtimeSize S [target, source, size] = .ok (S1, ns) ∧
      effect p S1 .calldatacopy ns = .ok S2 ∧ walk p ctx rest S2 = .ok recs :=
  walk_copy_inv (fun _ => by rw [walk]) h

theorem walk_codecopy_inv {p : Prog} {ctx : Ctx} {target source size : Ir.Expr}
    {rest : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.codecopy target source size rest) S = .ok recs) :
    ∃ S1 ns S2, nums p.cert.runtimeSize S [target, source, size] = .ok (S1, ns) ∧
      effect p S1 .codecopy ns = .ok S2 ∧ walk p ctx rest S2 = .ok recs :=
  walk_copy_inv (fun _ => by rw [walk]) h

theorem walk_returndatacopy_inv {p : Prog} {ctx : Ctx} {target source size : Ir.Expr}
    {rest : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.returndatacopy target source size rest) S = .ok recs) :
    ∃ S1 ns S2, nums p.cert.runtimeSize S [target, source, size] = .ok (S1, ns) ∧
      effect p S1 .returndatacopy ns = .ok S2 ∧ walk p ctx rest S2 = .ok recs :=
  walk_copy_inv (fun _ => by rw [walk]) h

theorem walk_mcopy_inv {p : Prog} {ctx : Ctx} {target source size : Ir.Expr}
    {rest : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.mcopy target source size rest) S = .ok recs) :
    ∃ S1 ns S2, nums p.cert.runtimeSize S [target, source, size] = .ok (S1, ns) ∧
      effect p S1 .mcopy ns = .ok S2 ∧ walk p ctx rest S2 = .ok recs :=
  walk_copy_inv (fun _ => by rw [walk]) h

namespace Setting

/-- A copy that writes `d` at `a` in memory, the scene and the machine
otherwise as they were: the walk goes on as intermediate code after the
same write, unless it touches a cell. -/
theorem copy_sim {E : Setting} (ok : E.Ok) {ctx : Ctx} {rest : Ir.Code} {S S3 : Sym}
    {recs : List Record} {o : Op} {rest3 : List Entry} {ν ν3 : Nat → U256} {back : Label}
    {hidden : Hidden} {f f3 : Asm.Frame} {m : Ir.Machine} {s : Ir.Scope} {T : Obligations}
    (ih : E.WalkOk ctx rest { S3 with stack := rest3, pc := S3.pc + 1 } recs)
    (r3 : E.Reaches f f3) (rel3 : E.Rel S3 ν3 back hidden f3 m s.vars)
    (agree : Agree ν ν3 S.table.size) (le : S.table.size ≤ S3.table.size)
    (sc : E.Scoped ctx s T ν S.table.size back hidden)
    (recOk : ∀ r ∈ recs, E.RecOk back hidden T ν S.table.size r)
    (atom3 : E.program.atoms[f3.pc]? = some (.op o)) (kind : o.kind = .operation)
    {ws : List U256} (args3 : operands? o.takes f3.stack =
      some (ws.map .word, rest3.map (Entry.val ν3 back) ++ hidden.stack))
    (restBelow : ∀ e ∈ rest3, e.Below S3.table.size) {a : Nat} {d : ByteArray}
    (miss : Ir.Cells.hit E.c.cells a d.size = false) {rs : List (Nat × Nat)} {mem : Memory}
    (view : mem.view = f3.memory.view.write a d)
    (plan : o.plan f3.msg f3.block f3.toScene ws =
      .reach rs fun _ => .next [] { f3.toScene with memory := mem }) :
    E.Sim f (rest.run E.c s { m with memory := m.memory.write a d }) := by
  have step := step_operate atom3 kind args3 (words_word _) plan
  exact ih.apply (r3.trans (Reaches.step step))
    (rel3.rewrite ok rest3 (S3.pc + 1) restBelow miss view rfl rfl rfl rfl (by simp [rel3.pc])
      rfl)
    agree le sc recOk

/-- A copy of the call data: the machine of intermediate code copies the
same bytes, unless it touches a cell. -/
theorem walk_calldatacopy {E : Setting} (ok : E.Ok) {ctx : Ctx} {target source size : Ir.Expr}
    {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.calldatacopy target source size rest) S = .ok recs) :
    E.WalkOk ctx (.calldatacopy target source size rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ns, S2, hns, he, hw⟩ := walk_calldatacopy_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ :=
    nums_sound ok [target, source, size] hns rel.models rel.wf rel.vars
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, _, _, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound ok he (rel.retable ext1)
  have vals : ns.map ν3 =
      [target.eval E.c s.vars, source.eval E.c s.vars, size.eval E.c s.vars] :=
    (List.map_congr_left fun n mem => ext3.value (lt1 n mem)).trans val1
  have restBelow : ∀ e ∈ rest3, e.Below S3.table.size := fun e mem =>
    rel3.below e (by rw [stack3]; exact List.mem_append_right _ mem)
  rw [vals] at args3
  by_cases hit : Ir.Cells.hit E.c.cells (target.eval E.c s.vars).toNat
      (size.eval E.c s.vars).toNat = true
  · left
    simp only [Ir.Code.run, hit, ↓reduceIte]
  · have miss : Ir.Cells.hit E.c.cells (target.eval E.c s.vars).toNat
        (size.eval E.c s.vars).toNat = false := by
      simpa using hit
    have run : (Ir.Code.calldatacopy target source size rest).run E.c s m =
        rest.run E.c s
          { m with
            memory := m.memory.write (target.eval E.c s.vars).toNat
              (Ir.padded E.c.calldata (source.eval E.c s.vars).toNat
                (size.eval E.c s.vars).toNat) } := by
      simp only [Ir.Code.run, miss, Bool.false_eq_true, ↓reduceIte]
    have data : f3.msg.data = E.c.calldata := by
      rw [rel3.base.msg]; exact ok.facts.calldata.symm
    rw [run]
    exact copy_sim ok (ih _ _ hw) r3 rel3 (ext1.agree.trans ext3.agree ext1.grows)
      (Nat.le_trans ext1.grows ext3.grows) sc recOk atom3 rfl args3 restBelow
      (by rw [padded_size]; exact miss)
      ((view_copy _ _ _ _ _).trans (by rw [data]))
      (calldatacopy_plan _ _ _ _ _ _)

/-- A copy of the code: the machine of intermediate code copies the same
bytes, unless it touches a cell. -/
theorem walk_codecopy {E : Setting} (ok : E.Ok) {ctx : Ctx} {target source size : Ir.Expr}
    {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.codecopy target source size rest) S = .ok recs) :
    E.WalkOk ctx (.codecopy target source size rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ns, S2, hns, he, hw⟩ := walk_codecopy_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ :=
    nums_sound ok [target, source, size] hns rel.models rel.wf rel.vars
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, _, _, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound ok he (rel.retable ext1)
  have vals : ns.map ν3 =
      [target.eval E.c s.vars, source.eval E.c s.vars, size.eval E.c s.vars] :=
    (List.map_congr_left fun n mem => ext3.value (lt1 n mem)).trans val1
  have restBelow : ∀ e ∈ rest3, e.Below S3.table.size := fun e mem =>
    rel3.below e (by rw [stack3]; exact List.mem_append_right _ mem)
  rw [vals] at args3
  by_cases hit : Ir.Cells.hit E.c.cells (target.eval E.c s.vars).toNat
      (size.eval E.c s.vars).toNat = true
  · left
    simp only [Ir.Code.run, hit, ↓reduceIte]
  · have miss : Ir.Cells.hit E.c.cells (target.eval E.c s.vars).toNat
        (size.eval E.c s.vars).toNat = false := by
      simpa using hit
    have run : (Ir.Code.codecopy target source size rest).run E.c s m =
        rest.run E.c s
          { m with
            memory := m.memory.write (target.eval E.c s.vars).toNat
              (Ir.padded E.c.code (source.eval E.c s.vars).toNat
                (size.eval E.c s.vars).toNat) } := by
      simp only [Ir.Code.run, miss, Bool.false_eq_true, ↓reduceIte]
    have code : f3.msg.code = E.c.code := by
      rw [rel3.base.msg]; exact ok.facts.code.symm
    rw [run]
    exact copy_sim ok (ih _ _ hw) r3 rel3 (ext1.agree.trans ext3.agree ext1.grows)
      (Nat.le_trans ext1.grows ext3.grows) sc recOk atom3 rfl args3 restBelow
      (by rw [padded_size]; exact miss)
      ((view_copy _ _ _ _ _).trans (by rw [code]))
      (codecopy_plan _ _ _ _ _ _)

/-- A copy of the data the last call returned: the machine of intermediate
code copies the same bytes, unless it touches a cell; past the end of the
data, both fail. -/
theorem walk_returndatacopy {E : Setting} (ok : E.Ok) {ctx : Ctx}
    {target source size : Ir.Expr} {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.returndatacopy target source size rest) S = .ok recs) :
    E.WalkOk ctx (.returndatacopy target source size rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ns, S2, hns, he, hw⟩ := walk_returndatacopy_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ :=
    nums_sound ok [target, source, size] hns rel.models rel.wf rel.vars
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, _, _, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound ok he (rel.retable ext1)
  have vals : ns.map ν3 =
      [target.eval E.c s.vars, source.eval E.c s.vars, size.eval E.c s.vars] :=
    (List.map_congr_left fun n mem => ext3.value (lt1 n mem)).trans val1
  have restBelow : ∀ e ∈ rest3, e.Below S3.table.size := fun e mem =>
    rel3.below e (by rw [stack3]; exact List.mem_append_right _ mem)
  have returned : f3.toScene.returndata = m.returned := rel3.base.returned
  rw [vals] at args3
  have plan := returndatacopy_plan f3.msg f3.block f3.toScene (target.eval E.c s.vars)
    (source.eval E.c s.vars) (size.eval E.c s.vars)
  by_cases big : (source.eval E.c s.vars).toNat + (size.eval E.c s.vars).toNat >
      m.returned.size
  · -- Past the end of the data returned: both fail.
    have run : (Ir.Code.returndatacopy target source size rest).run E.c s m = .failed := by
      simp only [Ir.Code.run, big, ↓reduceIte]
    rw [← returned] at big
    simp only [big, ↓reduceIte] at plan
    rw [run]
    right
    apply r3
    exact Good.halted (step_operate_fault atom3 rfl args3 (words_word _) plan)
      (fun _ no => by cases no) (.inr (.inl rfl))
  · have big' := big
    rw [← returned] at big'
    simp only [big', ↓reduceIte] at plan
    by_cases hit : Ir.Cells.hit E.c.cells (target.eval E.c s.vars).toNat
        (size.eval E.c s.vars).toNat = true
    · left
      simp only [Ir.Code.run, big, hit, ↓reduceIte]
    · have miss : Ir.Cells.hit E.c.cells (target.eval E.c s.vars).toNat
          (size.eval E.c s.vars).toNat = false := by
        simpa using hit
      have run : (Ir.Code.returndatacopy target source size rest).run E.c s m =
          rest.run E.c s
            { m with
              memory := m.memory.write (target.eval E.c s.vars).toNat
                (Ir.padded m.returned (source.eval E.c s.vars).toNat
                  (size.eval E.c s.vars).toNat) } := by
        simp only [Ir.Code.run, big, miss, Bool.false_eq_true, ↓reduceIte]
      rw [run]
      exact copy_sim ok (ih _ _ hw) r3 rel3 (ext1.agree.trans ext3.agree ext1.grows)
        (Nat.le_trans ext1.grows ext3.grows) sc recOk atom3 rfl args3 restBelow
        (by rw [padded_size]; exact miss) ((view_copy _ _ _ _ _).trans (by rw [returned]))
        plan

/-- A copy within memory: the machine of intermediate code copies the same
bytes, unless the source or the target touches a cell. -/
theorem walk_mcopy {E : Setting} (ok : E.Ok) {ctx : Ctx} {target source size : Ir.Expr}
    {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.mcopy target source size rest) S = .ok recs) :
    E.WalkOk ctx (.mcopy target source size rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ns, S2, hns, he, hw⟩ := walk_mcopy_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ :=
    nums_sound ok [target, source, size] hns rel.models rel.wf rel.vars
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, _, _, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound ok he (rel.retable ext1)
  have vals : ns.map ν3 =
      [target.eval E.c s.vars, source.eval E.c s.vars, size.eval E.c s.vars] :=
    (List.map_congr_left fun n mem => ext3.value (lt1 n mem)).trans val1
  have restBelow : ∀ e ∈ rest3, e.Below S3.table.size := fun e mem =>
    rel3.below e (by rw [stack3]; exact List.mem_append_right _ mem)
  rw [vals] at args3
  generalize ta : target.eval E.c s.vars = a at args3
  generalize sb : source.eval E.c s.vars = b at args3
  generalize sn : size.eval E.c s.vars = n at args3
  by_cases hit : (Ir.Cells.hit E.c.cells b.toNat n.toNat ||
      Ir.Cells.hit E.c.cells a.toNat n.toNat) = true
  · left
    simp only [Ir.Code.run, ta, sb, sn, hit, ↓reduceIte]
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hit
    obtain ⟨missB, missA⟩ := hit
    let d := m.memory.read b.toNat n.toNat
    have run : (Ir.Code.mcopy target source size rest).run E.c s m =
        rest.run E.c s { m with memory := m.memory.write a.toNat d } := by
      simp only [Ir.Code.run, ta, sb, sn, missA, missB, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte]
      rfl
    have dsize : d.size = n.toNat := Ir.Memory.size_read _ _ _
    -- The scene after the copy: the memory as intermediate code writes it.
    obtain ⟨mem, view, plan⟩ : ∃ mem : Memory, mem.view = f3.memory.view.write a.toNat d ∧
        Op.mcopy.plan f3.msg f3.block f3.toScene [a, b, n] =
          .reach [Memory.range b n, Memory.range a n] fun _ =>
            .next [] { f3.toScene with memory := mem } := by
      by_cases zero : n = 0
      · refine ⟨f3.toScene.memory, ?_, ?_⟩
        · rw [write_nothing _ _ (by rw [dsize, zero]; rfl)]
        · rw [mcopy_plan]
          simp only [zero, ↓reduceIte]
      · let expanded := f3.toScene.memory.touch b.toNat n.toNat
        refine ⟨expanded.write a.toNat (expanded.read b.toNat n.toNat), ?_, ?_⟩
        · unfold expanded
          rw [Memory.view_write, Memory.read_view, Memory.view_touch, Base.read ok rel3.base missB]
        · rw [mcopy_plan]
          simp only [zero, ↓reduceIte, range_ne zero]
          rfl
    rw [run]
    exact copy_sim ok (ih _ _ hw) r3 rel3 (ext1.agree.trans ext3.agree ext1.grows)
      (Nat.le_trans ext1.grows ext3.grows) sc recOk atom3 rfl args3 restBelow
      (by rw [dsize]; exact missA) view plan

end Setting

end Omegyu.Compile.Emit.Check
