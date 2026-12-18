import Omegyu.Compile.Emit.Law.Turn

/-!
# Loops

`walk_loop`: by induction on the turns left, a frame at the loop's head in
turn `i` (`AtHead`) runs as the turns of intermediate code from `i` do.
Each turn's body is walked once from atoms for the index, the state and the
heap; the ends of its turns land at the head with the words under the loop
and the cells `M` as at the entry (`fits`), the index one more and the
state's words, which is a frame at the head for turn `i + 1`.  The last
test leaves for after the loop.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| the entry does not check that there are as many initial words as state | `walk_loop_inv` |
| the turns' ends are not checked against the head (`fits`) | `walk_loop_inv` |
| the entry does not check that the counter is the heap | `walk_loop_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-- The context of a loop's body: the loop's landing at its head. -/
def loopCtx (ctx : Ctx) (S : Sym) (k : Nat) (label : Label) (idx : Nat) : Ctx :=
  { ctx with
    loop := some
      { landing := { id := ctx.landings, height := (S.stack.drop (k + 1)).length
                     params := k + 1, size := S.table.size }
        head := label, index := idx }
    landings := ctx.landings + 1 }

theorem turn_inv {p : Prog} {ctxOf : Nat → Ctx} {body : Ir.Code} {index : Ir.Var}
    {state : List Ir.Var} {S : Sym} {k : Nat} {base : List Entry} {M : List (Nat × Nat)}
    {pc cnt : Nat} {r : List Record × Sym × Nat × List Nat}
    (h : (do
      let x ← test p (head S k base M pc).1 (head S k base M pc).2.1 cnt
      let o ← walk p (ctxOf (head S k base M pc).2.1) body
        ((x.1.bind index (head S k base M pc).2.1).bindAll state (head S k base M pc).2.2)
      pure (o, { x.1 with pc := x.2 }, (head S k base M pc).2.1, (head S k base M pc).2.2)) =
        Except.ok (ε := String) r) :
    ∃ H idx values H1 after o, head S k base M pc = (H, idx, values) ∧
      test p H idx cnt = .ok (H1, after) ∧
      walk p (ctxOf idx) body ((H1.bind index idx).bindAll state values) = .ok o ∧
      r = (o, { H1 with pc := after }, idx, values) := by
  obtain ⟨⟨H1, after⟩, htest, h⟩ := bind_eq_ok h
  obtain ⟨o, hbody, h⟩ := bind_eq_ok h
  cases h
  exact ⟨_, _, _, H1, after, o, rfl, htest, hbody, rfl⟩

theorem walk_loop_inv {p : Prog} {ctx : Ctx} {count : Ir.Expr} {index : Ir.Var}
    {state : List Ir.Var} {init : List Ir.Expr} {body after : Ir.Code} {S : Sym}
    {recs : List Record} (h : walk p ctx (.loop count index state init body after) S = .ok recs) :
    ∃ S1 cnt S2 first S3 inits S5 label M H idx values H1 afterPc o a,
      num p.cert.runtimeSize S count = .ok (S1, cnt) ∧ S1.lit 0 = (S2, first) ∧
      nums p.cert.runtimeSize S2 init = .ok (S3, inits) ∧
      advance p true p.fuel (skipLabel p S3) = .ok S5 ∧
      p.atoms[S5.pc]? = some (.label label) ∧
      inits.length = state.length ∧
      S5.stack.take (state.length + 2) = inits.reverse.map .word ++ [.word first, .word cnt] ∧
      S5.counter = S5.heap ∧ (∀ x ∈ M, x ∈ S5.cells) ∧
      head S5 state.length (S5.stack.drop (state.length + 1)) M (S5.pc + 1) = (H, idx, values) ∧
      test p H idx cnt = .ok (H1, afterPc) ∧
      walk p (loopCtx ctx S5 state.length label idx) body
        ((H1.bind index idx).bindAll state values) = .ok o ∧
      fits ctx.landings label (S5.stack.drop (state.length + 1)) M o = true ∧
      walk p { ctx with landings := ctx.landings + 1 } after
        ({ H1 with pc := afterPc, vars := S5.vars }.bindAll state values) = .ok a ∧
      recs = o.filter (·.id != ctx.landings) ++ a := by
  rw [walk] at h
  obtain ⟨⟨S1, cnt⟩, hcnt, h⟩ := bind_eq_ok h
  obtain ⟨S2, first, hfirst⟩ : ∃ S2 first, S1.lit 0 = (S2, first) := ⟨_, _, rfl⟩
  simp only at h
  rw [hfirst] at h
  simp only at h
  obtain ⟨⟨S3, inits⟩, hinits, h⟩ := bind_eq_ok h
  simp only at h
  obtain ⟨S5, hadv, h⟩ := bind_eq_ok h
  split at h
  · rename_i label atom
    split at h
    · rename_i takes
      split at h
      · rename_i same
        simp only [Bool.and_eq_true, beq_iff_eq] at takes same
        obtain ⟨⟨o1, H1, idx1, values1⟩, hturn1, h⟩ := bind_eq_ok h
        obtain ⟨H, idx, values, H1', afterPc, o, hhead, htest, hbody, req⟩ :=
          turn_inv (ctxOf := loopCtx ctx S5 state.length label) hturn1
        split at h
        · rename_i fits1
          obtain ⟨x, hx, h⟩ := bind_eq_ok h
          cases hx
          obtain ⟨a, ha, h⟩ := bind_eq_ok h
          cases h
          cases req
          exact ⟨S1, cnt, S2, first, S3, inits, S5, label, S5.cells, H, _, _, H1', afterPc,
            _, a, hcnt, hfirst, hinits, hadv, atom, takes.1, takes.2, same, fun _ mem => mem, hhead,
            htest, hbody, fits1, ha, rfl⟩
        · obtain ⟨⟨o2, H2, idx2, values2⟩, hturn2, h⟩ := bind_eq_ok h
          obtain ⟨H', idx', values', H2', afterPc', o', hhead', htest', hbody', req'⟩ :=
            turn_inv (ctxOf := loopCtx ctx S5 state.length label) hturn2
          split at h
          · rename_i fits2
            obtain ⟨x, hx, h⟩ := bind_eq_ok h
            cases hx
            obtain ⟨a, ha, h⟩ := bind_eq_ok h
            cases h
            cases req'
            refine ⟨S1, cnt, S2, first, S3, inits, S5, label, _, H', _, _, H2', afterPc',
              _, a, hcnt, hfirst, hinits, hadv, atom, takes.1, takes.2, same, ?_, hhead', htest',
              hbody', fits2, ha, rfl⟩
            intro x mem
            exact (List.mem_filter.mp mem).1
          · obtain ⟨x, hx, h⟩ := bind_eq_ok h
            cases hx
      · cases h
    · cases h
  · cases h

namespace Setting

/-- A frame at a loop's head, `S`'s label, in turn `i` with the state's
words `vals`: under them the index and the words under the loop. -/
structure AtHead (E : Setting) (S : Sym) (ν : Nat → U256) (back : Label) (hidden : Hidden)
    (base : List Entry) (M : List (Nat × Nat)) (i : U256) (vals : List U256) (g : Asm.Frame)
    (m : Ir.Machine) : Prop where
  pc : g.pc = S.pc
  stack : g.stack =
    vals.reverse.map .word ++ .word i :: (base.map (Entry.val ν back) ++ hidden.stack)
  under : E.Under hidden g
  counter : g.memory.view.loadWord E.cert.frame = BitVec.ofNat 256 (m.heap - E.cert.heapBase)
  cells : ∀ o n, (o, n) ∈ M → g.memory.view.loadWord o = ν n
  base : E.Base g m

/-- A loop: from its head, each turn tests the index, runs the body, and
lands at the head again with the index one more, as the turns of
intermediate code do; the last test leaves for after the loop. -/
theorem walk_loop {E : Setting} (ok : E.Ok) {ctx : Ctx} {count : Ir.Expr} {index : Ir.Var}
    {state : List Ir.Var} {init : List Ir.Expr} {body after : Ir.Code}
    (ihBody : ∀ ctx S recs, walk E.prog ctx body S = .ok recs → E.WalkOk ctx body S recs)
    (ihAfter : ∀ ctx S recs, walk E.prog ctx after S = .ok recs → E.WalkOk ctx after S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.loop count index state init body after) S = .ok recs) :
    E.WalkOk ctx (.loop count index state init body after) S recs := by
  classical
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨S1, cnt, S2, first, S3, inits, S5, label, M, H, idx, values, H1, afterPc, o, a,
    hcnt, hfirst, hinits, hadv, atom, initsLen, takes, same, sub, hhead, htest, hbody, hfits, ha,
    rfl⟩ := walk_loop_inv h
  -- The entry: the count, the first index and the initial state, then the head.
  obtain ⟨ν1, t1, rfl, ext1, cntLt, cntν⟩ := num_sound ok count hcnt rel.models rel.wf rel.vars
  obtain ⟨t2, i2, hlit, ν2, st2⟩ := Table.lit_named ext1.models ext1.wf (0 : U256)
  rw [Sym.lit_split, hlit] at hfirst
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfirst
  have rel2 := (rel.retable ext1).retable st2.ext
  obtain ⟨ν3, t3, rfl, ext3, initsLt, initsν⟩ :=
    nums_sound ok init hinits rel2.models rel2.wf rel2.vars
  have rel3 := rel2.retable ext3
  obtain ⟨f4, r4, rel4⟩ := skipLabel_sound rel3
  obtain ⟨ν5, f5, r5, rel5, ext5, _, _⟩ := advance_sound ok true _ hadv rel4
  rw [skipLabel_table] at ext5
  have g1 : S.table.size ≤ t1.size := ext1.grows
  have g2 : t1.size ≤ t2.size := st2.grows
  have g3 : t2.size ≤ t3.size := ext3.grows
  have g5 : t3.size ≤ S5.table.size := ext5.grows
  have le5 : S.table.size ≤ S5.table.size := by omega
  have agree5 : Agree ν ν5 S.table.size :=
    ext1.agree.trans (st2.agree.trans (ext3.agree.trans ext5.agree g3) g2) g1
  have back5 : ∀ n, n < t1.size → ν5 n = ν1 n := fun n lt =>
    (ext5.agree _ (show n < t3.size by omega)).trans
      ((ext3.agree _ (show n < t2.size by omega)).trans (st2.agree _ lt))
  have cnt5 : ν5 cnt = count.eval E.c s.vars := (back5 _ cntLt).trans cntν
  have first5 : ν5 i2 = 0 :=
    (ext5.agree _ (show i2 < t3.size by have := st2.lt; omega)).trans
      ((ext3.agree _ st2.lt).trans st2.value)
  have inits5 : inits.map ν5 = init.map (·.eval E.c s.vars) := by
    rw [← initsν]
    exact List.map_congr_left fun n mem => ext5.agree _ (initsLt n mem)
  have cntLt5 : cnt < S5.table.size := by omega
  -- The words under the loop.
  have baseBelow : ∀ e ∈ S5.stack.drop (state.length + 1), e.Below S5.table.size :=
    fun e mem => rel5.below e (List.mem_of_mem_drop mem)
  have cellsOk : ∀ o n, (o, n) ∈ M → E.prog.cell o = true ∧ n < S5.table.size :=
    fun o n mem => ⟨(rel5.cells o n (sub _ mem)).1, (rel5.cells o n (sub _ mem)).2.1⟩
  -- What intermediate code runs.
  let turnF : U256 → List U256 → Ir.Target → Ir.Machine → Ir.Outcome :=
    fun i values next m =>
      body.run E.c { s with vars := (s.vars.set index i).bind state values, next } m
  let afterF : Ir.Target := fun values m =>
    after.run E.c { s with vars := s.vars.bind state values } m
  let N := (count.eval E.c s.vars).toNat
  -- Entering the head: past its label, the state `head` found.
  have enter : ∀ (i : U256) vals g m', vals.length = state.length →
      AtHead E S5 ν5 back hidden (S5.stack.drop (state.length + 1)) M i vals g m' →
      ∃ νH g1, E.Reaches g g1 ∧ Agree ν5 νH S5.table.size ∧ S5.table.size ≤ H.table.size ∧
        idx < H.table.size ∧ νH idx = i ∧ values.map νH = vals ∧
        (∀ a ∈ values, a < H.table.size) ∧ H.vars = S5.vars ∧
        E.Rel H νH back hidden g1 m' s.vars := by
    intro i vals g m' len hd
    have step := step_label (P := E.program) (program_atom hd.pc atom)
    obtain ⟨νH, agree, le, idxLt, idxν, valsν, valsLt, hvars, relH⟩ :=
      head_rel hhead rel5.models rel5.wf rel5.vars baseBelow cellsOk rel5.floor len
        (g := { g with pc := g.pc + 1 }) (by simp only [hd.pc]) hd.stack hd.under hd.counter
        hd.cells (hd.base.reframe rfl rfl rfl)
    exact ⟨νH, _, Reaches.step step, agree, le, idxLt, idxν, valsν, valsLt, hvars, relH⟩
  -- Each turn, by induction on the turns left.
  have sc' : ∀ vars', E.Scoped { ctx with landings := ctx.landings + 1 } { s with vars := vars' }
      T ν S.table.size back hidden := fun vars' =>
    { joins := fun j' l get => by
        obtain ⟨lt, good⟩ := sc.joins j' l get
        exact ⟨Nat.lt_succ_of_lt lt, good⟩
      loop := fun l get => by
        obtain ⟨lt, idx, good⟩ := sc.loop l get
        exact ⟨Nat.lt_succ_of_lt lt, idx, good⟩
      procs := sc.procs
      results := sc.results }
  have claim : ∀ j i vals g m', i + j = N → vals.length = state.length →
      AtHead E S5 ν5 back hidden (S5.stack.drop (state.length + 1)) M (BitVec.ofNat 256 i) vals
        g m' → E.Sim g (Ir.turns turnF afterF j i vals m') := by
    intro j
    induction j with
    | zero =>
      intro i vals g m' total len hd
      obtain ⟨νH, g1, r1, agreeH, leH, idxLt, idxν, valsν, valsLt, hvars, relH⟩ :=
        enter _ vals g m' len hd
      have cntH : νH cnt = count.eval E.c s.vars := (agreeH _ cntLt5).trans cnt5
      obtain ⟨ν6, ext6, vars6, _, above⟩ := test_sound ok htest idxLt (by omega) relH
      obtain ⟨g2, r2, rel6⟩ := above (by
        rw [idxν, cntH, show i = N by omega]
        exact not_ofNat_lt _)
      have valsν6 : values.map ν6 = vals := by
        rw [← valsν]
        exact List.map_congr_left fun a mem => ext6.agree _ (valsLt a mem)
      have varsA : E.VarsOk { H1 with pc := afterPc, vars := S5.vars } ν6 s.vars :=
        fun v n get => rel6.vars v n (by show H1.vars.get? v = some n; rw [vars6, hvars]; exact get)
      have bound := VarsOk.bindAll (E := E) state values varsA
        (fun a mem => Nat.lt_of_lt_of_le (valsLt a mem) ext6.grows)
        (by have := congrArg List.length valsν; simp only [List.length_map] at this; omega)
      rw [valsν6] at bound
      have relA := rel6.revars
        (S' := { H1 with pc := afterPc, vars := S5.vars }.bindAll state values) rfl bound
      have agree6 : Agree ν ν6 S.table.size := agree5.trans (agreeH.trans ext6.agree leH) le5
      exact (ihAfter _ _ _ ha).apply (r1.trans r2) relA agree6
        (Nat.le_trans le5 (Nat.le_trans leH ext6.grows)) (sc' _)
        fun r mem => recOk r (List.mem_append_right _ mem)
    | succ j ih =>
      intro i vals g m' total len hd
      obtain ⟨νH, g1, r1, agreeH, leH, idxLt, idxν, valsν, valsLt, hvars, relH⟩ :=
        enter _ vals g m' len hd
      have cntH : νH cnt = count.eval E.c s.vars := (agreeH _ cntLt5).trans cnt5
      obtain ⟨ν6, ext6, vars6, below, _⟩ := test_sound ok htest idxLt (by omega) relH
      obtain ⟨g2, r2, rel6⟩ := below (by
        rw [idxν, cntH]
        exact ofNat_lt (by omega))
      have valsν6 : values.map ν6 = vals := by
        rw [← valsν]
        exact List.map_congr_left fun a mem => ext6.agree _ (valsLt a mem)
      have idx6 : ν6 idx = BitVec.ofNat 256 i := (ext6.agree _ idxLt).trans idxν
      have idxLt6 : idx < H1.table.size := Nat.lt_of_lt_of_le idxLt ext6.grows
      -- The body, from after the test.
      have bound := VarsOk.bindAll (E := E) (S := H1.bind index idx) state values
        (VarsOk.bind (E := E) rel6.vars idxLt6)
        (fun a mem => Nat.lt_of_lt_of_le (valsLt a mem) ext6.grows)
        (by have := congrArg List.length valsν; simp only [List.length_map] at this; omega)
      rw [idx6, valsν6] at bound
      have relB := rel6.revars (S' := (H1.bind index idx).bindAll state values) rfl bound
      have agree6 : Agree ν ν6 S.table.size := agree5.trans (agreeH.trans ext6.agree leH) le5
      have le6 : S.table.size ≤ H1.table.size := Nat.le_trans le5 (Nat.le_trans leH ext6.grows)
      let guard : List Asm.Val → Prop := fun vals' =>
        vals'.length = state.length + 1 + (S5.stack.drop (state.length + 1)).length ∧
        (∀ v ∈ vals'.take state.length, ∃ w, v = .word w) ∧
        vals'[state.length]? = some (.word (BitVec.ofNat 256 (i + 1)))
      let T' : Obligations := fun id' vals' m'' =>
        if id' = ctx.landings then
          if guard vals' then Ir.turns turnF afterF j (i + 1) (argsOf state.length vals') m''
          else .touched
        else T id' vals' m''
      have scB : E.Scoped (loopCtx ctx S5 state.length label idx)
          { s with vars := (s.vars.set index (BitVec.ofNat 256 i)).bind state vals
                   next := Ir.turns turnF afterF j (i + 1) }
          T' ν6 H1.table.size back hidden :=
        { joins := fun j' l get => by
            obtain ⟨lt, good⟩ := sc.joins j' l get
            refine ⟨Nat.lt_succ_of_lt lt, fun vals' m'' => ?_⟩
            simp only [T', Nat.ne_of_lt lt, ↓reduceIte]
            exact good vals' m''
          loop := fun l get => by
            simp only [loopCtx, Option.some.injEq] at get
            subst get
            refine ⟨Nat.lt_succ_self _, idxLt6, fun ws rest m'' len' height => ?_⟩
            simp only at len' height
            have g : guard (ws.reverse.map .word ++ .word (ν6 idx + 1) :: rest) := by
              refine ⟨by simp only [List.length_append, List.length_map, List.length_reverse,
                List.length_cons]; omega, fun v mem => ?_, ?_⟩
              · rw [List.take_append, List.take_of_length_le (by simp; omega)] at mem
                simp only [List.length_map, List.length_reverse, show ws.length = state.length
                  by omega, Nat.sub_self, List.take_zero, List.append_nil, List.mem_map] at mem
                obtain ⟨w, _, rfl⟩ := mem
                exact ⟨w, rfl⟩
              · rw [List.getElem?_append_right (by simp; omega)]
                simp [show ws.length = state.length by omega, idx6]
                exact ofNat_succ i
            simp only [T', ↓reduceIte, g]
            rw [argsOf_append (by omega)]
          procs := sc.procs
          results := sc.results }
      have recOkB : ∀ r ∈ o, E.RecOk back hidden T' ν6 H1.table.size r := by
        intro r mem
        by_cases mine : r.id = ctx.landings
        · -- The end of a turn lands at the head for the next.
          unfold fits at hfits
          simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hfits
          obtain ⟨⟨hlabel, hbase⟩, hcells⟩ := hfits r (List.mem_filter.mpr ⟨mem, by simp [mine]⟩)
          refine ⟨S5.pc, by rw [hlabel]; exact target_of_atom ok atom,
            fun ν' f' m'' agree lands => ?_⟩
          simp only [T', mine, ↓reduceIte]
          split
          · rename_i g
            obtain ⟨glen, gwords, gidx⟩ := g
            have agree' : Agree ν5 ν' S5.table.size :=
              agreeH.trans (ext6.agree.trans agree ext6.grows) leH
            have long : state.length < (r.stack.map (Entry.val ν' back)).length := by omega
            have parts := words_split long gwords
            rw [List.getElem?_eq_getElem long] at gidx
            rw [Option.some.inj gidx] at parts
            have rlen : r.stack.length = state.length + 1 +
                (S5.stack.drop (state.length + 1)).length := by simpa using glen
            have hdrop : r.stack.drop (state.length + 1) = S5.stack.drop (state.length + 1) := by
              rwa [show r.stack.length - (S5.stack.drop (state.length + 1)).length =
                state.length + 1 by omega] at hbase
            have under : (r.stack.map (Entry.val ν' back)).drop (state.length + 1) =
                (S5.stack.drop (state.length + 1)).map (Entry.val ν5 back) := by
              rw [← List.map_drop, hdrop]
              apply List.map_congr_left
              intro e emem
              cases e with
              | word n =>
                have := baseBelow (.word n) emem
                simp only [Entry.Below] at this
                simp only [Entry.val, agree' n this]
              | _ => rfl
            rw [under] at parts
            refine ih (i + 1) _ f' m'' (by omega) (by simp [argsOf]; omega)
              { pc := lands.pc, stack := ?_, under := lands.under
                counter := lands.counter.trans lands.heap
                cells := fun o n mem' => ?_
                base := lands.base }
            · rw [lands.stack]
              conv => lhs; rw [parts]
              rw [List.append_assoc]
              rfl
            · have := hcells (o, n) mem'
              obtain ⟨_, held⟩ := lands.cells o n (lookup_mem this)
              rw [held, agree' n (cellsOk o n mem').2]
          · exact Or.inl rfl
        · have other : r ∈ o.filter (·.id != ctx.landings) ++ a :=
            List.mem_append_left _ (List.mem_filter.mpr ⟨mem, by simp [mine]⟩)
          exact RecOk.reobligate ((recOk r other).mono agree6 le6)
            (by simp only [T', mine, ↓reduceIte])
      exact (r1.trans r2).sim (ihBody _ _ _ hbody ν6 back hidden g2 m' _ T' relB scB recOkB)
  -- The first turn starts from the entry.
  have entry : AtHead E S5 ν5 back hidden (S5.stack.drop (state.length + 1)) M
      (BitVec.ofNat 256 0) (init.map (·.eval E.c s.vars)) f5 m :=
    { pc := rel5.pc
      stack := by
        rw [rel5.stack]
        conv => lhs; rw [split_entry initsLen takes]
        simp [Entry.val, List.map_reverse, ← inits5, first5]
      under := rel5.under
      counter := by rw [rel5.counter, same]; exact rel5.heap
      cells := fun o n mem => (rel5.cells o n (sub _ mem)).2.2
      base := rel5.base }
  exact (r4.trans r5).sim (claim N 0 _ f5 m (by omega)
    (by simp only [List.length_map]; have := congrArg List.length inits5; simp at this; omega)
    entry)

end Setting

end Omegyu.Compile.Emit.Check
