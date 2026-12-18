import Omegyu.Compile.Emit.Law.Walk

/-!
# A loop's turn

The pieces of a loop's proof: past the label of its head (`skipLabel_sound`),
the state `head` finds describes a frame at the head (`head_rel`), the test
goes on into the body below the count and leaves for after the loop at it
(`test_sound`), and the end of a turn lands at the head with the state's
words and the index one more, as the loop's obligation says
(`walk_continue`).

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| the end of a turn does not check how many words of state it leaves | `walk_continue_inv` |
| the end of a turn subtracts one from the index | `walk_continue_inv` |
| the test checks the negated comparison | `test_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-- Past the label the code may start at, where a jump landed. -/
def skipLabel (p : Prog) (S : Sym) : Sym :=
  match p.atoms[S.pc]? with
  | some (.label _) => { S with pc := S.pc + 1 }
  | _ => S

theorem skipLabel_table (p : Prog) (S : Sym) : (skipLabel p S).table = S.table := by
  unfold skipLabel; split <;> rfl

theorem test_inv {p : Prog} {H H1 : Sym} {idx cnt after : Nat}
    (h : test p H idx cnt = .ok (H1, after)) :
    ∃ H2 t3 lt done c rest, advance p false p.fuel H = .ok H2 ∧
      H2.table.op .lt [idx, cnt] = (t3, lt) ∧ p.atoms[H2.pc]? = some (.op .jumpi) ∧
      H2.stack = .label done :: .word c :: rest ∧ t3.truth t3.size c = (true, lt) ∧
      p.target done = some after ∧
      H1 = { H2 with table := t3, stack := rest, pc := H2.pc + 1 } := by
  unfold test at h
  obtain ⟨H2, hadv, h⟩ := bind_eq_ok h
  obtain ⟨t3, lt, hop⟩ : ∃ t3 lt, H2.table.op .lt [idx, cnt] = (t3, lt) := ⟨_, _, rfl⟩
  rw [Sym.op_split, hop] at h
  simp only at h
  split at h
  · rename_i atom
    split at h
    · rename_i done c rest shape
      split at h
      · rename_i truth
        split at h
        · rename_i after' target
          cases h
          simp only [beq_iff_eq] at atom truth
          exact ⟨H2, t3, lt, done, c, rest, hadv, hop, atom, shape, truth, target, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem compute_lt (msg : Message) (block : Block) (x y : U256) :
    compute msg block .lt [x, y] = some (Ir.ofBool (decide (x < y))) := rfl

/-- A label the program defines is where `target` finds it. -/
theorem target_of_atom {E : Setting} (ok : E.Ok) {l : Label} {i : Nat}
    (atom : E.prog.atoms[i]? = some (.label l)) : E.prog.target l = some i := by
  have once := ok.distinct
  simp only [Prog.distinct, Array.all_eq_true] at once
  have ilt : i < E.prog.atoms.size := (Array.getElem?_eq_some_iff.mp atom).1
  have := once i (by simpa using ilt)
  simp only [Array.getElem_zipIdx, Array.getElem?_eq_getElem ilt, Option.some.injEq] at this atom
  simpa [atom] using this

theorem ofNat_succ (i : Nat) : BitVec.ofNat 256 i + 1 = BitVec.ofNat 256 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

theorem ofNat_lt {i : Nat} {c : U256} (h : i < c.toNat) : BitVec.ofNat 256 i < c := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat]
  have := c.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  exact h

theorem not_ofNat_lt (c : U256) : ¬ BitVec.ofNat 256 c.toNat < c := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact BitVec.lt_irrefl c

theorem split_entry {st : List Entry} {inits : List Nat} {first cnt k : Nat}
    (len : inits.length = k)
    (takes : st.take (k + 2) = inits.reverse.map .word ++ [.word first, .word cnt]) :
    st = inits.reverse.map .word ++ .word first :: st.drop (k + 1) := by
  have top : st.take (k + 1) = inits.reverse.map .word ++ [.word first] := by
    have := congrArg (List.take (k + 1)) takes
    rw [List.take_take, Nat.min_eq_left (by omega)] at this
    rw [this, List.take_append]
    simp [len, List.take_of_length_le]
  conv => lhs; rw [← List.take_append_drop (k + 1) st]
  rw [top]
  simp

theorem argsOf_append {ws : List U256} {k : Nat} (len : ws.length = k) (rest : List Asm.Val) :
    argsOf k (ws.reverse.map .word ++ rest) = ws := by
  rw [argsOf, List.take_append, List.take_of_length_le (by simp [len])]
  simp [len, List.map_reverse, Function.comp_def, valWord]

theorem words_split {vals : List Asm.Val} {k : Nat} (long : k < vals.length)
    (words : ∀ v ∈ vals.take k, ∃ w, v = .word w) :
    vals = (argsOf k vals).reverse.map .word ++ vals[k] :: vals.drop (k + 1) := by
  have top : (argsOf k vals).reverse.map Asm.Val.word = vals.take k := by
    simp only [argsOf, List.map_reverse, List.reverse_reverse, List.map_map]
    conv => rhs; rw [← List.map_id (vals.take k)]
    apply List.map_congr_left
    intro v mem
    obtain ⟨w, rfl⟩ := words v mem
    rfl
  rw [top, ← List.drop_eq_getElem_cons long, List.take_append_drop]

theorem walk_continue_inv {p : Prog} {ctx : Ctx} {state : List Ir.Expr} {S : Sym}
    {recs : List Record} (h : walk p ctx (.continue_ state) S = .ok recs) :
    ∃ l S1 ns S2 one S3 next S4 rest, ctx.loop = some l ∧
      nums p.cert.runtimeSize S state = .ok (S1, ns) ∧ S1.lit 1 = (S2, one) ∧
      S2.op .add [l.index, one] = (S3, next) ∧ advance p false p.fuel S3 = .ok S4 ∧
      p.atoms[S4.pc]? = some (.op .jump) ∧ S4.stack = .label l.head :: rest ∧
      ns.length + 1 = l.landing.params ∧ rest.length = l.landing.height + l.landing.params ∧
      rest.take l.landing.params = ns.reverse.map .word ++ [.word next] ∧
      S4.counter = S4.heap ∧
      recs = [{ id := l.landing.id, label := l.head, stack := rest, cells := S4.cells
                heap := S4.heap }] := by
  rw [walk] at h
  split at h
  · rename_i l get
    obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
    obtain ⟨S2, one, hone⟩ : ∃ S2 one, S1.lit 1 = (S2, one) := ⟨_, _, rfl⟩
    simp only at h
    rw [hone] at h
    simp only at h
    obtain ⟨S3, next, hnext⟩ : ∃ S3 next, S2.op .add [l.index, one] = (S3, next) :=
      ⟨_, _, rfl⟩
    rw [hnext] at h
    simp only at h
    obtain ⟨S4, hadv, h⟩ := bind_eq_ok h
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
            obtain ⟨⟨⟨head, count⟩, len⟩, top⟩ := fits
            subst head
            exact ⟨l, S1, ns, S2, one, S3, next, S4, rest, get, hns, hone, hnext, hadv, atom,
              shape, count, len, top, same, rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

namespace Setting

theorem skipLabel_sound {E : Setting} {S : Sym} {ν : Nat → U256} {back : Label}
    {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars}
    (rel : E.Rel S ν back hidden f m vars) :
    ∃ f', E.Reaches f f' ∧ E.Rel (skipLabel E.prog S) ν back hidden f' m vars := by
  unfold skipLabel
  split
  · rename_i l get
    have step := step_label (program_atom rel.pc get)
    exact ⟨_, Reaches.step step, rel.moved S.stack (S.pc + 1) rel.below rfl rfl rfl rfl rfl
      (by simp only [rel.pc]) rel.stack⟩
  · exact ⟨f, Reaches.refl _ _, rel⟩

/-- A loop's test: below the count, the assembly goes on into the body;
else it jumps to after the loop. -/
theorem test_sound {E : Setting} (ok : E.Ok) {H H1 : Sym} {idx cnt after : Nat}
    (h : test E.prog H idx cnt = .ok (H1, after)) (idxLt : idx < H.table.size)
    (cntLt : cnt < H.table.size) {ν : Nat → U256} {back : Label} {hidden : Hidden}
    {g : Asm.Frame} {m : Ir.Machine} {vars : Ir.Vars} (rel : E.Rel H ν back hidden g m vars) :
    ∃ ν1, Table.Ext E.facts H.table ν H1.table ν1 ∧ H1.vars = H.vars ∧
      (ν idx < ν cnt → ∃ g1, E.Reaches g g1 ∧ E.Rel H1 ν1 back hidden g1 m vars) ∧
      (¬ ν idx < ν cnt →
        ∃ g1, E.Reaches g g1 ∧ E.Rel { H1 with pc := after } ν1 back hidden g1 m vars) := by
  obtain ⟨H2, t3, lt, done, c, rest, hadv, hop, atom, shape, truth, target, rfl⟩ := test_inv h
  obtain ⟨ν2, g2, r2, rel2, ext2, vars2, _⟩ := advance_sound ok false _ hadv rel
  have idxν : ν2 idx = ν idx := ext2.agree _ idxLt
  have cntν : ν2 cnt = ν cnt := ext2.agree _ cntLt
  obtain ⟨t3', lt', hop', ν3, st3⟩ := Table.op_named (F := E.facts) (v := Ir.ofBool (decide
    (ν idx < ν cnt))) .lt [idx, cnt] rel2.models rel2.wf
    (by intro a mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        have := ext2.grows
        rcases mem with rfl | rfl <;> omega)
    (by simp only [List.map_cons, List.map_nil, compute_lt, idxν, cntν])
  rw [hop] at hop'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hop'
  have rel3 := rel2.retable st3.ext
  have restBelow : ∀ e ∈ rest, e.Below t3.size := fun e mem =>
    rel3.below e (by show e ∈ H2.stack; rw [shape]; simp [mem])
  have stack : g2.stack =
      .label done :: .word (ν3 c) :: (rest.map (Entry.val ν3 back) ++ hidden.stack) := by
    rw [rel3.stack]; show (H2.stack.map _ ++ _) = _; rw [shape]; rfl
  have zero := Table.truth_zero st3.models t3.size c
  rw [truth] at zero
  simp only [↓reduceIte, st3.value] at zero
  have ext : Table.Ext E.facts H.table ν t3 ν3 := ext2.trans st3.ext
  let go (pc : Nat) : Asm.Frame :=
    { g2 with pc, stack := rest.map (Entry.val ν3 back) ++ hidden.stack }
  have relAt : ∀ pc, E.Rel { H2 with table := t3, stack := rest, pc } ν3 back hidden (go pc) m
      vars := fun pc => rel3.moved rest pc restBelow rfl rfl rfl rfl rfl rfl rfl
  refine ⟨ν3, ext, vars2, fun below => ?_, fun above => ?_⟩
  · have czero : ν3 c = 0 := zero.mpr (by simp [Ir.ofBool, below])
    have step : Asm.step .unbounded E.program g2 = .next (go (H2.pc + 1)) := by
      rw [← rel2.pc]
      simp only [Asm.step, program_atom rel2.pc atom, stack, czero]
      rfl
    exact ⟨_, r2.trans (Reaches.step step), relAt _⟩
  · have cne : ν3 c ≠ 0 := fun czero => zero.mp czero (by simp [Ir.ofBool, above])
    have step : Asm.step .unbounded E.program g2 = .next (go after) := by
      simp only [Asm.step, program_atom rel2.pc atom, stack, cne, ↓reduceIte, Asm.Frame.jump,
        target_eq ok target]
      rfl
    exact ⟨_, r2.trans (Reaches.step step), relAt _⟩

/-- The state at a loop's head describes a frame there: the index, the
state's words and the heap the new atoms, the words under them and the
cells `M` the entry's. -/
theorem head_rel {E : Setting} {S : Sym} {k : Nat} {base : List Entry} {M : List (Nat × Nat)}
    {pc : Nat} {H : Sym} {idx : Nat} {values : List Nat}
    (h : head S k base M pc = (H, idx, values)) {ν : Nat → U256}
    (models : S.table.Models E.facts ν) (wf : S.table.WF) {vars : Ir.Vars}
    (varsOk : E.VarsOk S ν vars) (baseBelow : ∀ e ∈ base, e.Below S.table.size)
    (cellsOk : ∀ o n, (o, n) ∈ M → E.prog.cell o = true ∧ n < S.table.size)
    {back : Label} {hidden : Hidden} (floor : hidden.floor ≤ S.floor)
    {i : U256} {vals : List U256} (len : vals.length = k) {g : Asm.Frame} {m : Ir.Machine}
    (pcEq : g.pc = pc)
    (stack : g.stack =
      vals.reverse.map .word ++ .word i :: (base.map (Entry.val ν back) ++ hidden.stack))
    (under : E.Under hidden g)
    (counter : g.memory.view.loadWord E.cert.frame = BitVec.ofNat 256 (m.heap - E.cert.heapBase))
    (cells : ∀ o n, (o, n) ∈ M → g.memory.view.loadWord o = ν n) (base' : E.Base g m) :
    ∃ νH, Agree ν νH S.table.size ∧ S.table.size ≤ H.table.size ∧ idx < H.table.size ∧
      νH idx = i ∧ values.map νH = vals ∧ (∀ a ∈ values, a < H.table.size) ∧
      H.vars = S.vars ∧ E.Rel H νH back hidden g m vars := by
  have eq : head S k base M pc =
      ({ S with
          table := (S.table.atom.1.atoms k).1.atom.1
          stack := (S.table.atom.1.atoms k).2.reverse.map .word ++ .word S.table.size :: base
          cells := M, counter := (S.table.atom.1.atoms k).1.size
          heap := (S.table.atom.1.atoms k).1.size, pc },
        S.table.size, (S.table.atom.1.atoms k).2) := rfl
  rw [eq] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have st1 := Table.atom_step models wf i
  rw [Table.atom_index] at st1
  obtain ⟨ν2, agree2, models2, wf2, size2, vals2, idx2⟩ :=
    Table.atoms_step k S.table.atom.1 vals len st1.models st1.wf (F := E.facts)
  rw [Table.atom_size] at agree2 size2 idx2
  generalize hT : S.table.atom.1.atoms k = T at agree2 models2 wf2 size2 vals2 idx2 ⊢
  have st3 := Table.atom_step models2 wf2 (BitVec.ofNat 256 (m.heap - E.cert.heapBase))
  rw [Table.atom_index] at st3
  have size3 : T.1.atom.1.size = S.table.size + k + 2 := by rw [Table.atom_size]; omega
  have agree : Agree ν (upd ν2 T.1.size (BitVec.ofNat 256 (m.heap - E.cert.heapBase)))
      S.table.size :=
    st1.agree.trans (agree2.trans st3.agree (by omega)) (by omega)
  have idxν : upd ν2 T.1.size (BitVec.ofNat 256 (m.heap - E.cert.heapBase)) S.table.size = i :=
    (st3.agree _ (by omega)).trans ((agree2 _ (by omega)).trans st1.value)
  have valsν : T.2.map (upd ν2 T.1.size (BitVec.ofNat 256 (m.heap - E.cert.heapBase))) = vals := by
    rw [← vals2]
    exact List.map_congr_left fun a mem => st3.agree _ (by have := idx2 a mem; omega)
  have baseν : base.map (Entry.val (upd ν2 T.1.size (BitVec.ofNat 256
      (m.heap - E.cert.heapBase))) back) = base.map (Entry.val ν back) :=
    List.map_congr_left fun e mem => by
      cases e with
      | word n =>
        have := baseBelow (.word n) mem
        simp only [Entry.Below] at this
        simp only [Entry.val, agree n this]
      | _ => rfl
  refine ⟨_, agree, show S.table.size ≤ T.1.atom.1.size by omega,
    show S.table.size < T.1.atom.1.size by omega, idxν, valsν,
    fun a mem => show a < T.1.atom.1.size by have := idx2 a mem; omega, rfl, ?_⟩
  exact
    { models := st3.models
      wf := st3.wf
      base := base'
      pc := pcEq
      stack := by
        rw [stack, List.map_append, List.map_cons, baseν, List.map_map, List.map_reverse, ← valsν]
        simp [Entry.val, idxν, Function.comp_def]
      floor := floor
      under := under
      below := by
        intro e mem
        simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_cons] at mem
        rcases mem with ⟨a, amem, rfl⟩ | rfl | mem
        · have := idx2 a amem
          show a < T.1.atom.1.size
          omega
        · show S.table.size < T.1.atom.1.size; omega
        · have := baseBelow e mem
          show e.Below T.1.atom.1.size
          cases e <;> simp only [Entry.Below] at * <;> first | trivial | omega
      vars := fun v n get => by
        obtain ⟨lt, value⟩ := varsOk v n get
        exact ⟨show n < T.1.atom.1.size by omega, value.trans (agree n lt).symm⟩
      counterBelow := st3.lt
      counter := counter.trans st3.value.symm
      heapBelow := st3.lt
      heap := st3.value
      cells := fun o n mem => by
        obtain ⟨cell, lt⟩ := cellsOk o n mem
        exact ⟨cell, show n < T.1.atom.1.size by omega, (cells o n mem).trans (agree n lt).symm⟩ }

/-- The end of a loop's turn: it lands at the loop's head with the state's
words and the index one more, as the loop's obligation says. -/
theorem walk_continue {E : Setting} (ok : E.Ok) {ctx : Ctx} {state : List Ir.Expr} {S : Sym}
    {recs : List Record} (h : walk E.prog ctx (.continue_ state) S = .ok recs) :
    E.WalkOk ctx (.continue_ state) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨l, S1, ns, S2, one, S3, next, S4, rest, get, hns, hone, hnext, hadv, atom, shape,
    count, len, top, same, rfl⟩ := walk_continue_inv h
  obtain ⟨_, idxLt, good⟩ := sc.loop l get
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := nums_sound ok state hns rel.models rel.wf rel.vars
  -- The literal one and the next index.
  obtain ⟨t2, i2, hlit, ν2, st2⟩ := Table.lit_named ext1.models ext1.wf (1 : U256)
  rw [Sym.lit_split, hlit] at hone
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hone
  have idx2 : l.index < t2.size := by have := ext1.grows; have := st2.grows; omega
  have idxν : ν2 l.index = ν l.index :=
    (st2.agree _ (by have := ext1.grows; omega)).trans (ext1.agree _ idxLt)
  obtain ⟨t3, i3, hop, ν3, st3⟩ := Table.op_named (F := E.facts) (v := ν l.index + 1) .add
    [l.index, i2] st2.models st2.wf
    (by intro a mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact idx2
        · exact st2.lt)
    (by simp only [List.map_cons, List.map_nil, compute_add, idxν, st2.value])
  rw [Sym.op_split, hop] at hnext
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hnext
  have rel3 := ((rel.retable ext1).retable st2.ext).retable st3.ext
  obtain ⟨ν4, f4, r4, rel4, ext4, _, _⟩ := advance_sound ok false _ hadv rel3
  obtain ⟨pc, target, landsOk⟩ := recOk _ List.mem_cons_self
  have stack : f4.stack = .label l.head :: (rest.map (Entry.val ν4 back) ++ hidden.stack) := by
    rw [rel4.stack, shape]; rfl
  have step : Asm.step .unbounded E.program f4 =
      .next { f4 with pc, stack := rest.map (Entry.val ν4 back) ++ hidden.stack } := by
    simp only [Asm.step, program_atom rel4.pc atom, stack, Asm.Frame.jump, target_eq ok target]
    rfl
  have lands : E.Lands back hidden
      { id := l.landing.id, label := l.head, stack := rest, cells := S4.cells, heap := S4.heap }
      pc ν4 { f4 with pc, stack := rest.map (Entry.val ν4 back) ++ hidden.stack } m :=
    { pc := rfl, stack := rfl, under := rel4.under
      counter := by rw [← same]; exact rel4.counter
      heap := rel4.heap
      cells := fun o n mem => ⟨(rel4.cells o n mem).1, (rel4.cells o n mem).2.2⟩
      base := rel4.base.reframe rfl rfl rfl }
  have agree : Agree ν ν4 S.table.size :=
    ext1.agree.trans (st2.agree.trans (st3.agree.trans ext4.agree st3.grows) st2.grows)
      ext1.grows
  have sim := landsOk ν4 _ m agree lands
  have nextν : ν4 i3 = ν l.index + 1 := (ext4.agree _ st3.lt).trans st3.value
  have vals : rest.map (Entry.val ν4 back) = (ns.map ν4).reverse.map .word ++
      .word (ν l.index + 1) :: (rest.drop l.landing.params).map (Entry.val ν4 back) := by
    conv => lhs; rw [← List.take_append_drop l.landing.params rest]
    rw [top]
    simp [Entry.val, List.map_reverse, nextν]
  have words : ns.map ν4 = state.map (·.eval E.c s.vars) := by
    rw [← val1]
    apply List.map_congr_left
    intro n mem
    have lt := lt1 n mem
    exact (ext4.agree _ (show n < t3.size by have := st2.grows; have := st3.grows; omega)).trans
      ((st3.agree _ (by have := st2.grows; omega)).trans (st2.agree _ lt))
  have obligation : T l.landing.id (rest.map (Entry.val ν4 back)) m =
      (Ir.Code.continue_ state).run E.c s m := by
    rw [vals, good (ns.map ν4) _ m (by simpa using count)
      (by simp only [List.length_map, List.length_drop]; omega), words]
    rfl
  rw [obligation] at sim
  exact r4.sim ((Reaches.step step).sim sim)

end Setting

end Omegyu.Compile.Emit.Check
