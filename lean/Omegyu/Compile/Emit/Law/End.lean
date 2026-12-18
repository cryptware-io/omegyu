import Omegyu.Compile.Emit.Law.Outside

/-!
# Ends: stop, return and revert

`walk_stop`, `walk_ret` and `walk_revert` prove `WalkOk` for the ends of
code that name their data: the walk settles on the ending operation, whose
data, touching no cell, are the bytes the machine of intermediate code
holds.  A stop or a return leaves the world the machine mirrors; a revert
the world the call started in.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| a stop does not check the `STOP` atom | `walk_stop_inv` |
| a return does not check its operands | `walk_ret_inv` |
| a revert does not check its operands | `walk_revert_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-- An atom that runs an operation on words and halts. -/
theorem step_operate_halt {P : Asm.Program} {f : Asm.Frame} {o : Op}
    (atom : P.atoms[f.pc]? = some (.op o)) (kind : o.kind = .operation) {vs rest : List Asm.Val}
    (args : operands? o.takes f.stack = some (vs, rest)) {ws : List U256}
    (words : Asm.Val.words vs = some ws) {rs : List (Nat × Nat)} {out : Outcome}
    (plan : o.plan f.msg f.block f.toScene ws = .reach rs fun _ => .halt out) :
    Asm.step .unbounded P f = .halt out := by
  simp only [Asm.step, atom, kind, Asm.Frame.operate, args, words, plan, perform_unbounded]

theorem stop_plan (msg : Message) (block : Block) (s : Scene) :
    Op.stop.plan msg block s [] = .reach [] fun _ => .halt (.returned .empty) := rfl

theorem return_plan (msg : Message) (block : Block) (s : Scene) (a n : U256) :
    Op.return.plan msg block s [a, n] =
      .reach [Memory.range a n] fun _ =>
        .halt (.returned (s.memory.read (Memory.range a n).1 (Memory.range a n).2)) := rfl

theorem revert_plan (msg : Message) (block : Block) (s : Scene) (a n : U256) :
    Op.revert.plan msg block s [a, n] =
      .reach [Memory.range a n] fun _ =>
        .halt (.reverted (s.memory.read (Memory.range a n).1 (Memory.range a n).2)) := rfl

/-- The operands of an operation on words the walk holds. -/
theorem operands_entries (ν : Nat → U256) (back : Label) (hidden : List Asm.Val) {k : Nat}
    {xs : List Nat} (rest : List Entry) (takes : xs.length = k) :
    operands? k ((xs.map Entry.word ++ rest).map (Entry.val ν back) ++ hidden) =
      some ((xs.map ν).map .word, rest.map (Entry.val ν back) ++ hidden) := by
  have inner : operands? k (xs.map Entry.word ++ rest) = some (xs.map .word, rest) := by
    unfold operands?
    rw [← takes]
    simp
  have := operands_map (Entry.val ν back) hidden inner
  simpa [List.map_append, List.map_map, Function.comp_def, Entry.val] using this

theorem walk_stop_inv {p : Prog} {ctx : Ctx} {S : Sym} {recs : List Record}
    (h : walk p ctx .stop S = .ok recs) :
    ∃ S1, settle p p.fuel S = .ok S1 ∧ p.atoms[S1.pc]? = some (.op .stop) := by
  rw [walk] at h
  obtain ⟨S1, hs, h⟩ := bind_eq_ok h
  refine ⟨S1, hs, ?_⟩
  by_cases atom : p.atoms[S1.pc]? = some (.op .stop)
  · exact atom
  · have no : (p.atoms[S1.pc]? == some (.op .stop)) = false := by simpa using atom
    simp only [no, Bool.false_eq_true, ↓reduceIte] at h
    cases h

theorem walk_ret_inv {p : Prog} {ctx : Ctx} {offset size : Ir.Expr} {S : Sym}
    {recs : List Record} (h : walk p ctx (.ret offset size) S = .ok recs) :
    ∃ S1 ns S2 S3, nums p.cert.runtimeSize S [offset, size] = .ok (S1, ns) ∧
      settle p p.fuel S1 = .ok S2 ∧ operation p S2 .return = .ok (ns, S3) := by
  rw [walk] at h
  obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
  obtain ⟨S2, hs, h⟩ := bind_eq_ok h
  obtain ⟨⟨args, S3⟩, hop, h⟩ := bind_eq_ok h
  by_cases same : args = ns
  · subst same
    exact ⟨S1, args, S2, S3, hns, hs, hop⟩
  · have no : (args == ns) = false := by simpa using same
    simp only [no, Bool.false_eq_true, ↓reduceIte] at h
    cases h

theorem walk_revert_inv {p : Prog} {ctx : Ctx} {offset size : Ir.Expr} {S : Sym}
    {recs : List Record} (h : walk p ctx (.revert offset size) S = .ok recs) :
    ∃ S1 ns S2 S3, nums p.cert.runtimeSize S [offset, size] = .ok (S1, ns) ∧
      settle p p.fuel S1 = .ok S2 ∧ operation p S2 .revert = .ok (ns, S3) := by
  rw [walk] at h
  obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
  obtain ⟨S2, hs, h⟩ := bind_eq_ok h
  obtain ⟨⟨args, S3⟩, hop, h⟩ := bind_eq_ok h
  by_cases same : args = ns
  · subst same
    exact ⟨S1, args, S2, S3, hns, hs, hop⟩
  · have no : (args == ns) = false := by simpa using same
    simp only [no, Bool.false_eq_true, ↓reduceIte] at h
    cases h

namespace Setting

/-- The walk settled on an operation on the nodes of an offset and a size:
the frame runs to it, with the words of the two on top of its stack. -/
theorem ending_sound {E : Setting} (ok : E.Ok) {o : Op} {offset size : Ir.Expr}
    {S S1 S2 S3 : Sym} {ns : List Nat}
    (hns : nums E.prog.cert.runtimeSize S [offset, size] = .ok (S1, ns))
    (hs : settle E.prog E.prog.fuel S1 = .ok S2) (hop : operation E.prog S2 o = .ok (ns, S3))
    {ν : Nat → U256} {back : Label} {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine}
    {vars : Ir.Vars} (rel : E.Rel S ν back hidden f m vars) :
    ∃ (ν2 : Nat → U256) (f2 : Asm.Frame) (rest : List Asm.Val), E.Reaches f f2 ∧
      E.Rel S2 ν2 back hidden f2 m vars ∧ E.program.atoms[f2.pc]? = some (.op o) ∧
      operands? o.takes f2.stack =
        some ([offset.eval E.c vars, size.eval E.c vars].map Asm.Val.word, rest) := by
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ :=
    nums_sound ok [offset, size] hns rel.models rel.wf rel.vars
  obtain ⟨ν2, f2, r2, rel2, ext2, _, _⟩ := settle_sound ok _ hs (rel.retable ext1)
  obtain ⟨rest, atom, stack, takes, rfl⟩ := operation_inv hop
  refine ⟨ν2, f2, rest.map (Entry.val ν2 back) ++ hidden.stack, r2, rel2,
    program_atom rel2.pc atom, ?_⟩
  rw [rel2.stack, stack, operands_entries ν2 back hidden.stack rest takes]
  have vals : ns.map ν2 = [offset.eval E.c vars, size.eval E.c vars] :=
    (List.map_congr_left fun n mem => ext2.value (lt1 n mem)).trans val1
  rw [vals]

/-- A stop: nothing returned, the world the machine mirrors. -/
theorem walk_stop {E : Setting} (ok : E.Ok) {ctx : Ctx} {S : Sym} {recs : List Record}
    (h : walk E.prog ctx .stop S = .ok recs) : E.WalkOk ctx .stop S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, hs, atom⟩ := walk_stop_inv h
  obtain ⟨ν1, f1, r1, rel1, _, _, _⟩ := settle_sound ok _ hs rel
  right
  apply r1
  have args : operands? Op.stop.takes f1.stack = some ([], f1.stack) := by
    simp [operands?, Op.takes]
  have step := step_operate_halt (program_atom rel1.pc atom) rfl args rfl
    (stop_plan f1.msg f1.block f1.toScene)
  exact Good.returned step (.inr (.inl ⟨rfl, rel1.base.world⟩))

/-- A return of bytes of memory, the bytes the machine of intermediate code
holds, and the world it mirrors. -/
theorem walk_ret {E : Setting} (ok : E.Ok) {ctx : Ctx} {offset size : Ir.Expr} {S : Sym}
    {recs : List Record} (h : walk E.prog ctx (.ret offset size) S = .ok recs) :
    E.WalkOk ctx (.ret offset size) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ns, S2, S3, hns, hs, hop⟩ := walk_ret_inv h
  obtain ⟨ν2, f2, rest, r2, rel2, atom, args⟩ := ending_sound ok hns hs hop rel
  let o := (offset.eval E.c s.vars).toNat
  let n := (size.eval E.c s.vars).toNat
  by_cases hit : Ir.Cells.hit E.c.cells o n = true
  · left
    simp only [Ir.Code.run, o, n] at hit ⊢
    simp only [hit, ↓reduceIte]
  have miss : Ir.Cells.hit E.c.cells o n = false := by simpa using hit
  have run : (Ir.Code.ret offset size).run E.c s m = .returned (m.memory.read o n) m := by
    simp only [Ir.Code.run, o, n] at miss ⊢
    simp only [miss, Bool.false_eq_true, ↓reduceIte]
  rw [run]
  right
  apply r2
  have step := step_operate_halt atom rfl args (words_word _)
    (return_plan f2.msg f2.block f2.toScene _ _)
  exact Good.returned step (.inr (.inl
    ⟨(read_range_view _ _ _).trans (Base.read_miss ok rel2.base miss), rel2.base.world⟩))

/-- A revert with bytes of memory, the bytes the machine of intermediate
code holds. -/
theorem walk_revert {E : Setting} (ok : E.Ok) {ctx : Ctx} {offset size : Ir.Expr} {S : Sym}
    {recs : List Record} (h : walk E.prog ctx (.revert offset size) S = .ok recs) :
    E.WalkOk ctx (.revert offset size) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, ns, S2, S3, hns, hs, hop⟩ := walk_revert_inv h
  obtain ⟨ν2, f2, rest, r2, rel2, atom, args⟩ := ending_sound ok hns hs hop rel
  let o := (offset.eval E.c s.vars).toNat
  let n := (size.eval E.c s.vars).toNat
  by_cases hit : Ir.Cells.hit E.c.cells o n = true
  · left
    simp only [Ir.Code.run, o, n] at hit ⊢
    simp only [hit, ↓reduceIte]
  have miss : Ir.Cells.hit E.c.cells o n = false := by simpa using hit
  have run : (Ir.Code.revert offset size).run E.c s m = .reverted (m.memory.read o n) := by
    simp only [Ir.Code.run, o, n] at miss ⊢
    simp only [miss, Bool.false_eq_true, ↓reduceIte]
  rw [run]
  right
  apply r2
  have step := step_operate_halt atom rfl args (words_word _)
    (revert_plan f2.msg f2.block f2.toScene _ _)
  exact Good.halted step (fun _ no => by cases no) (.inr (.inl
    ⟨(read_range_view _ _ _).trans (Base.read_miss ok rel2.base miss), rfl⟩))

end Setting

end Omegyu.Compile.Emit.Check
