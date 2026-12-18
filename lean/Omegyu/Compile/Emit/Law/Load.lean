import Omegyu.Compile.Emit.Law.Bytes

/-!
# Reads of memory and of returned data

`walk_mload`, `walk_keccak` and `walk_returndatasize` prove `WalkOk` for the
operations that read memory or what the last call returned and bind the
word to a variable.  An access of memory that touches a guarded cell is
`.touched`; any other reads bytes outside the cells, which the frame's
memory holds as the machine's, so the word bound is the one intermediate
code binds.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `mload` is checked as `SLOAD` | `walk_mload_inv` |
| `keccak`'s operands are checked as `[size, offset]` | `walk_keccak_inv` |
| `returndatasize` is checked as `CALLDATASIZE` | `walk_returndatasize_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

theorem keccak_plan (msg : Message) (block : Block) (s : Scene) (a n : U256) :
    Op.keccak256.plan msg block s [a, n] =
      .reach [Memory.range a n] fun _ =>
        .next [U256.ofBytes (Keccak.hash
            (s.memory.read (Memory.range a n).1 (Memory.range a n).2))]
          { s with memory := s.memory.touch (Memory.range a n).1 (Memory.range a n).2 } := rfl

theorem returndatasize_plan (msg : Message) (block : Block) (s : Scene) :
    Op.returndatasize.plan msg block s [] =
      .reach [] fun _ => .next [BitVec.ofNat 256 s.returndata.size] s := rfl

theorem walk_mload_inv {p : Prog} {ctx : Ctx} {v : Ir.Var} {offset : Ir.Expr} {rest : Ir.Code}
    {S : Sym} {recs : List Record} (h : walk p ctx (.mload v offset rest) S = .ok recs) :
    ∃ S1 o S2 n, num p.cert.runtimeSize S offset = .ok (S1, o) ∧
      effectResult p S1 .mload [o] = .ok (S2, n) ∧ walk p ctx rest (S2.bind v n) = .ok recs := by
  rw [walk] at h
  obtain ⟨⟨S1, o⟩, ho, h⟩ := bind_eq_ok h
  obtain ⟨⟨S2, n⟩, hn, h⟩ := bind_eq_ok h
  exact ⟨S1, o, S2, n, ho, hn, h⟩

theorem walk_keccak_inv {p : Prog} {ctx : Ctx} {v : Ir.Var} {offset size : Ir.Expr}
    {rest : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.keccak v offset size rest) S = .ok recs) :
    ∃ S1 ns S2 n, nums p.cert.runtimeSize S [offset, size] = .ok (S1, ns) ∧
      effectResult p S1 .keccak256 ns = .ok (S2, n) ∧
      walk p ctx rest (S2.bind v n) = .ok recs := by
  rw [walk] at h
  obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
  obtain ⟨⟨S2, n⟩, hn, h⟩ := bind_eq_ok h
  exact ⟨S1, ns, S2, n, hns, hn, h⟩

theorem walk_returndatasize_inv {p : Prog} {ctx : Ctx} {v : Ir.Var} {rest : Ir.Code} {S : Sym}
    {recs : List Record} (h : walk p ctx (.returndatasize v rest) S = .ok recs) :
    ∃ S2 n, effectResult p S .returndatasize [] = .ok (S2, n) ∧
      walk p ctx rest (S2.bind v n) = .ok recs := by
  rw [walk] at h
  obtain ⟨⟨S2, n⟩, hn, h⟩ := bind_eq_ok h
  exact ⟨S2, n, hn, h⟩

namespace Setting

/-- A read of a word of memory: the word the machine of intermediate code
holds there, unless the read touches a cell. -/
theorem walk_mload {E : Setting} (ok : E.Ok) {ctx : Ctx} {v : Ir.Var} {offset : Ir.Expr}
    {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record} (h : walk E.prog ctx (.mload v offset rest) S = .ok recs) :
    E.WalkOk ctx (.mload v offset rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, o, S2, n, ho, hn, hw⟩ := walk_mload_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := num_sound ok offset ho rel.models rel.wf rel.vars
  obtain ⟨S2', e, rfl, rfl⟩ := effectResult_inv hn
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, _, _, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound ok e (rel.retable ext1)
  have oval : ν3 o = offset.eval E.c s.vars := (ext3.value lt1).trans val1
  by_cases hit : Ir.Cells.hit E.c.cells (offset.eval E.c s.vars).toNat 32 = true
  · left
    simp only [Ir.Code.run, hit, ↓reduceIte]
  · have miss : Ir.Cells.hit E.c.cells (offset.eval E.c s.vars).toNat 32 = false := by
      simpa using hit
    let x := m.memory.loadWord (offset.eval E.c s.vars).toNat
    have run : (Ir.Code.mload v offset rest).run E.c s m =
        rest.run E.c { s with vars := s.vars.set v x } m := by
      simp only [Ir.Code.run, miss, Bool.false_eq_true, ↓reduceIte]
      rfl
    have word : f3.toScene.memory.view.loadWord (ν3 o).toNat = x := by
      rw [oval]
      unfold Ir.Memory.loadWord
      rw [Base.read ok rel3.base miss]
      rfl
    have plan := mload_plan f3.msg f3.block f3.toScene (ν3 o)
    rw [word] at plan
    obtain ⟨f4, step, rel4⟩ :=
      rel3.touched atom3 rfl stack3 args3 (Memory.view_touch _ _ _) plan
    have rel5 := Rel.bound (S := { S3 with stack := rest3, pc := S3.pc + 1 }) v rel4
    have agree : Agree ν (upd ν3 S3.table.size x) S.table.size :=
      ((ext1.agree.trans ext3.agree ext1.grows).trans (agree_upd ν3 x (Nat.le_refl _))
        (Nat.le_trans ext1.grows ext3.grows))
    have le : S.table.size ≤ S3.table.atom.1.size := by
      rw [Table.atom_size]; have := Nat.le_trans ext1.grows ext3.grows; omega
    rw [run]
    exact (ih _ _ hw).apply (r3.trans (Reaches.step step)) rel5 agree le (sc.revars _) recOk

/-- A hash of memory: the hash of the bytes the machine of intermediate code
holds there, unless they touch a cell. -/
theorem walk_keccak {E : Setting} (ok : E.Ok) {ctx : Ctx} {v : Ir.Var} {offset size : Ir.Expr}
    {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.keccak v offset size rest) S = .ok recs) :
    E.WalkOk ctx (.keccak v offset size rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ns, S2, n, hns, hn, hw⟩ := walk_keccak_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ :=
    nums_sound ok [offset, size] hns rel.models rel.wf rel.vars
  obtain ⟨S2', e, rfl, rfl⟩ := effectResult_inv hn
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, _, _, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound ok e (rel.retable ext1)
  have vals : ns.map ν3 = [offset.eval E.c s.vars, size.eval E.c s.vars] :=
    (List.map_congr_left fun n mem => ext3.value (lt1 n mem)).trans val1
  by_cases hit : Ir.Cells.hit E.c.cells (offset.eval E.c s.vars).toNat
      (size.eval E.c s.vars).toNat = true
  · left
    simp only [Ir.Code.run, hit, ↓reduceIte]
  · have miss : Ir.Cells.hit E.c.cells (offset.eval E.c s.vars).toNat
        (size.eval E.c s.vars).toNat = false := by
      simpa using hit
    let x := U256.ofBytes (Keccak.hash
      (m.memory.read (offset.eval E.c s.vars).toNat (size.eval E.c s.vars).toNat))
    have run : (Ir.Code.keccak v offset size rest).run E.c s m =
        rest.run E.c { s with vars := s.vars.set v x } m := by
      simp only [Ir.Code.run, miss, Bool.false_eq_true, ↓reduceIte]
      rfl
    have plan : Op.keccak256.plan f3.msg f3.block f3.toScene (ns.map ν3) =
        .reach [Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)] fun _ =>
          .next [x]
            { f3.toScene with
              memory := f3.toScene.memory.touch
                (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).1
                (Memory.range (offset.eval E.c s.vars) (size.eval E.c s.vars)).2 } := by
      rw [vals, keccak_plan, Memory.read_range, Base.read ok rel3.base miss]
    obtain ⟨f4, step, rel4⟩ :=
      rel3.touched atom3 rfl stack3 args3 (Memory.view_touch _ _ _) plan
    have rel5 := Rel.bound (S := { S3 with stack := rest3, pc := S3.pc + 1 }) v rel4
    have agree : Agree ν (upd ν3 S3.table.size x) S.table.size :=
      ((ext1.agree.trans ext3.agree ext1.grows).trans (agree_upd ν3 x (Nat.le_refl _))
        (Nat.le_trans ext1.grows ext3.grows))
    have le : S.table.size ≤ S3.table.atom.1.size := by
      rw [Table.atom_size]; have := Nat.le_trans ext1.grows ext3.grows; omega
    rw [run]
    exact (ih _ _ hw).apply (r3.trans (Reaches.step step)) rel5 agree le (sc.revars _) recOk

/-- The size of the data the last call returned: the size of what the
machine of intermediate code holds as returned. -/
theorem walk_returndatasize {E : Setting} (ok : E.Ok) {ctx : Ctx} {v : Ir.Var} {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.returndatasize v rest) S = .ok recs) :
    E.WalkOk ctx (.returndatasize v rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S2, n, hn, hw⟩ := walk_returndatasize_inv h
  obtain ⟨S2', e, rfl, rfl⟩ := effectResult_inv hn
  obtain ⟨S3, rest3, ν3, f3, r3, rel3, ext3, _, _, atom3, stack3, _, rfl, args3⟩ :=
    effect_sound (xs := []) ok e rel
  let x := BitVec.ofNat 256 m.returned.size
  have plan := returndatasize_plan f3.msg f3.block f3.toScene
  rw [show f3.toScene.returndata = m.returned from rel3.base.returned] at plan
  obtain ⟨f4, step, rel4⟩ := rel3.result atom3 rfl stack3 args3 plan
  have rel5 := Rel.bound (S := { S3 with stack := rest3, pc := S3.pc + 1 }) v rel4
  have agree : Agree ν (upd ν3 S3.table.size x) S.table.size :=
    ext3.agree.trans (agree_upd ν3 x (Nat.le_refl _)) ext3.grows
  have le : S.table.size ≤ S3.table.atom.1.size := by
    rw [Table.atom_size]; have := ext3.grows; omega
  exact (ih _ _ hw).apply (r3.trans (Reaches.step step)) rel5 agree le (sc.revars _) recOk

end Setting

end Omegyu.Compile.Emit.Check
