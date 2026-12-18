import Omegyu.Compile.Emit.Law.Walk

/-!
# Invocations

`walk_invoke`: an invocation jumps to the procedure's entry with where to
return and the arguments on top of the invoker's words.  The procedure runs
as its routine (`ProcOk`), told that what it does not own is the invoker's
words and the cells below its floor, which hold what they held at the jump.
The return lands where the walk resumed: the results and the heap new
atoms, the cells below the procedure's floor still known, since the
procedure left them as they were.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| an invocation does not check the floor against the procedure's | `walk_invoke_inv` |
| an invocation keeps the cells at and above the procedure's floor | `walk_invoke_inv` |
| an invocation does not check the arguments under the labels | `walk_invoke_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-- The state after an invocation returns: the results and the heap new
atoms, the cells below the procedure's floor kept. -/
def returned (S : Sym) (sm : Summary) (results : List Ir.Var) (below : List Entry)
    (resume : Nat) : Sym :=
  let t := S.table.atoms sm.results
  ({ S with
      table := t.1.atom.1, stack := t.2.reverse.map Entry.word ++ below.drop sm.params
      cells := S.cells.filter (·.1 < sm.floor), counter := t.1.atom.2, heap := t.1.atom.2
      pc := resume } : Sym).bindAll results t.2

theorem walk_invoke_inv {p : Prog} {ctx : Ctx} {q : Ir.Proc} {args : List Ir.Expr}
    {results : List Ir.Var} {rest : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.invoke q args results rest) S = .ok recs) :
    ∃ sm S1 ns S2 bl below resume, ctx.procs.lookup q = some (some sm) ∧
      args.length = sm.params ∧ results.length = sm.results ∧
      nums p.cert.runtimeSize S args = .ok (S1, ns) ∧ advance p false p.fuel S1 = .ok S2 ∧
      p.atoms[S2.pc]? = some (.op .jump) ∧ S2.stack = .label sm.entry :: .label bl :: below ∧
      below.take sm.params = ns.reverse.map .word ∧ sm.params ≤ below.length ∧
      S2.counter = S2.heap ∧ (sm.fresh = true → S2.table.literal? S2.heap = some 0) ∧
      S2.floor ≤ sm.floor ∧ p.target bl = some resume ∧
      walk p ctx rest (returned S2 sm results below resume) = .ok recs := by
  rw [walk] at h
  split at h
  · rename_i sm get
    split at h
    · rename_i counts
      obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
      obtain ⟨S2, hadv, h⟩ := bind_eq_ok h
      simp only at h
      split at h
      · rename_i atom
        split at h
        · rename_i entry bl below shape
          split at h
          · rename_i enters
            split at h
            · rename_i heap
              split at h
              · rename_i floor
                split at h
                · rename_i resume target
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
                    Bool.not_eq_true'] at counts atom enters heap floor
                  obtain ⟨⟨same, top⟩, long⟩ := enters
                  subst same
                  refine ⟨sm, S1, ns, S2, bl, below, resume, get, counts.1, counts.2, hns, hadv,
                    atom, shape, top, long, heap.1, ?_, floor, target, h⟩
                  intro fresh
                  rcases heap.2 with no | lit
                  · rw [fresh] at no; cases no
                  · exact lit
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

namespace Setting

/-- An invocation: the assembly enters the procedure with the arguments and
where to return; the return lands where the walk resumed, with the results
new atoms, the heap new, and the cells below the procedure's floor as the
invocation left them. -/
theorem walk_invoke {E : Setting} (ok : E.Ok) {ctx : Ctx} {q : Ir.Proc} {args : List Ir.Expr}
    {results : List Ir.Var} {rest : Ir.Code}
    (ih : ∀ S recs, walk E.prog ctx rest S = .ok recs → E.WalkOk ctx rest S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.invoke q args results rest) S = .ok recs) :
    E.WalkOk ctx (.invoke q args results rest) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨sm, S1, ns, S2, bl, below, resume, get, alen, rlen, hns, hadv, atom, shape, top, long,
    same, fresh, floor, resumes, hw⟩ := walk_invoke_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := nums_sound ok args hns rel.models rel.wf rel.vars
  obtain ⟨ν2, f2, r2, rel2, ext2, _, _⟩ := advance_sound ok false _ hadv (rel.retable ext1)
  obtain ⟨pc, target, good⟩ := sc.procs q sm get
  let xs := args.map (·.eval E.c s.vars)
  have values : ns.map ν2 = xs :=
    (List.map_congr_left fun n mem => ext2.value (lt1 n mem)).trans val1
  have parts : below = ns.reverse.map .word ++ below.drop sm.params := by
    rw [← top]; exact (List.take_append_drop _ _).symm
  have belowBelow : ∀ e ∈ below, e.Below S2.table.size := fun e mem =>
    rel2.below e (by rw [shape]; simp [mem])
  -- What the procedure does not own: the invoker's words and its cells.
  let hidden' : Hidden :=
    ⟨(below.drop sm.params).map (Entry.val ν2 back) ++ hidden.stack, sm.floor,
      fun o => f2.memory.view.loadWord o⟩
  have stack : f2.stack =
      .label sm.entry :: .label bl :: (xs.reverse.map .word ++ hidden'.stack) := by
    rw [rel2.stack, shape, ← values]
    conv => lhs; rw [parts]
    simp [Entry.val, List.map_reverse, hidden']
  let f3 : Asm.Frame :=
    { f2 with pc, stack := .label bl :: (xs.reverse.map .word ++ hidden'.stack) }
  have step : Asm.step .unbounded E.program f2 = .next f3 := by
    simp only [Asm.step, program_atom rel2.pc atom, stack, Asm.Frame.jump, target_eq ok target]
    rfl
  let after : Ir.Target := fun values m =>
    rest.run E.c { s with vars := s.vars.bind results values } m
  have backOk : E.BackOk bl hidden' sm.results after := by
    refine ⟨resume, resumes, ?_⟩
    intro f4 m4 rs rslen pc4 stack4 under4 counter4 base4
    obtain ⟨ν3, agree3, models3, wf3, size3, vals3, idx3⟩ :=
      Table.atoms_step sm.results S2.table rs rslen rel2.models rel2.wf (F := E.facts)
    let x : U256 := BitVec.ofNat 256 (m4.heap - E.cert.heapBase)
    have st := Table.atom_step models3 wf3 x
    let ν4 := upd ν3 (S2.table.atoms sm.results).1.size x
    have agree : Agree ν2 ν4 S2.table.size :=
      agree3.trans st.agree (by rw [size3]; omega)
    have rsν : (S2.table.atoms sm.results).2.map ν4 = rs := by
      rw [← vals3]
      exact List.map_congr_left fun a mem => st.agree a (by have := idx3 a mem; omega)
    have hlt : (S2.table.atoms sm.results).1.atom.2 <
        (S2.table.atoms sm.results).1.atom.1.size := by
      rw [Table.atom_index, Table.atom_size]; omega
    have grows : S2.table.size ≤ (S2.table.atoms sm.results).1.atom.1.size := by
      rw [Table.atom_size, size3]; omega
    have rel4 : E.Rel
        { S2 with
          table := (S2.table.atoms sm.results).1.atom.1
          stack := (S2.table.atoms sm.results).2.reverse.map Entry.word ++ below.drop sm.params
          cells := S2.cells.filter (·.1 < sm.floor)
          counter := (S2.table.atoms sm.results).1.atom.2
          heap := (S2.table.atoms sm.results).1.atom.2, pc := resume }
        ν4 back hidden f4 m4 s.vars :=
      { models := st.models
        wf := st.wf
        base := base4
        pc := pc4
        stack := by
          rw [stack4]
          simp only [hidden', List.map_append, List.map_map, List.map_reverse,
            ← List.append_assoc]
          congr 1
          congr 1
          · rw [← rsν]
            simp [Function.comp_def, Entry.val]
          · apply List.map_congr_left
            intro e mem
            cases e with
            | word n =>
              have := belowBelow (.word n) (List.mem_of_mem_drop mem)
              simp only [Entry.val, agree n this]
            | _ => rfl
        floor := rel2.floor
        under := fun o cell lt => by
          rw [under4 o cell (Nat.lt_of_lt_of_le lt (Nat.le_trans rel2.floor floor))]
          exact rel2.under o cell lt
        below := by
          intro e mem
          change e ∈ (S2.table.atoms sm.results).2.reverse.map Entry.word ++
            below.drop sm.params at mem
          rcases List.mem_append.mp mem with mem | mem
          · simp only [List.mem_map, List.mem_reverse] at mem
            obtain ⟨a, amem, rfl⟩ := mem
            have := idx3 a amem
            simp only [Entry.Below]
            rw [Table.atom_size, size3]
            omega
          · have := belowBelow e (List.mem_of_mem_drop mem)
            cases e <;> simp only [Entry.Below] at * <;> first | trivial | omega
        vars := fun v n get' => by
          obtain ⟨lt, value⟩ := rel2.vars v n get'
          exact ⟨Nat.lt_of_lt_of_le lt grows, value.trans (agree n lt).symm⟩
        counterBelow := hlt
        counter := counter4.trans st.value.symm
        heapBelow := hlt
        heap := st.value
        cells := fun o n mem => by
          obtain ⟨mem, below'⟩ := List.mem_filter.mp mem
          simp only [decide_eq_true_eq] at below'
          obtain ⟨cell, lt, held⟩ := rel2.cells o n mem
          refine ⟨cell, Nat.lt_of_lt_of_le lt grows, ?_⟩
          rw [under4 o cell below', agree n lt]
          exact held }
    have rel5 := rel4.revars (S' := returned S2 sm results below resume)
      (vars' := s.vars.bind results rs) rfl (by
        have := VarsOk.bindAll (E := E) results (S2.table.atoms sm.results).2 rel4.vars
          (fun a mem => by
            have := idx3 a mem
            show a < (S2.table.atoms sm.results).1.atom.1.size
            rw [Table.atom_size, size3]
            omega)
          (by
            have := congrArg List.length vals3
            rw [List.length_map, rslen] at this
            rw [rlen, this])
        rwa [rsν] at this)
    have agree' : Agree ν ν4 S.table.size :=
      (ext1.agree.trans ext2.agree ext1.grows).trans agree (Nat.le_trans ext1.grows ext2.grows)
    exact (ih _ _ hw).apply (s := { s with vars := s.vars.bind results rs }) (Reaches.refl _ _)
      rel5 agree' (Nat.le_trans (Nat.le_trans ext1.grows ext2.grows) grows) (sc.revars _) recOk
  have sim := good xs after bl hidden' f3 m (by simp [xs, alen]) backOk rfl rfl (Nat.le_refl _)
    (fun _ _ _ => rfl) (by rw [rel2.counter, same]; exact rel2.heap)
    (fun fr => by rw [← rel2.heap]; exact Table.literal_value rel2.models (fresh fr))
    (rel2.base.reframe rfl rfl rfl)
  exact r2.sim ((Reaches.step step).sim sim)

end Setting

end Omegyu.Compile.Emit.Check
