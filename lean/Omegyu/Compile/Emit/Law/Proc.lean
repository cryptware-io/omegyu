import Omegyu.Compile.Emit.Law.Walk

/-!
# Procedures and returns

`walk_proc`: a procedure the certificate lists is checked from its entry,
whatever its invoker leaves under where it returns (`bodyStart_rel`), and
so runs as its routine (`ProcOk`); the code in its scope then runs as its
walk says.  `walk_yield`: a return jumps to the label the invocation pushed,
with the results on top of what the procedure does not own and the cells
below its floor as it found them, which is where `BackOk` resumes.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| a procedure's body may record jumps to landings outside it | `walk_proc_inv` |
| a yield does not check the return label under the results | `walk_yield_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

theorem walk_yield_inv {p : Prog} {ctx : Ctx} {results : List Ir.Expr} {S : Sym}
    {recs : List Record} (h : walk p ctx (.yield results) S = .ok recs) :
    ∃ k S1 ns S2, ctx.results = some k ∧ results.length = k ∧
      nums p.cert.runtimeSize S results = .ok (S1, ns) ∧ advance p false p.fuel S1 = .ok S2 ∧
      p.atoms[S2.pc]? = some (.op .jump) ∧ S2.stack = .back :: ns.reverse.map .word ∧
      S2.counter = S2.heap ∧ recs = [] := by
  rw [walk] at h
  split at h
  · rename_i k get
    split at h
    · rename_i len
      obtain ⟨⟨S1, ns⟩, hns, h⟩ := bind_eq_ok h
      obtain ⟨S2, hadv, h⟩ := bind_eq_ok h
      simp only at h
      split at h
      · rename_i shape
        split at h
        · rename_i same
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at shape same len
          exact ⟨k, S1, ns, S2, get, len, hns, hadv, shape.1, shape.2, same, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The table a procedure's body starts with, and the node of its heap: the
word 0 when it is entered only where nothing has been allocated, else an
atom. -/
def bodyTable (b : ProcCert) : Table × Nat :=
  let (t, empty) := ({} : Table).lit 0
  if b.fresh then (t, empty) else t.atom

/-- Where the walk of a procedure's body starts: where to return on top of
the arguments, new atoms. -/
def bodyStart (b : ProcCert) (params : List Ir.Var) (entry : Nat) : Sym :=
  let (t, h) := bodyTable b
  let (t, as) := t.atoms params.length
  ({ table := t, stack := .back :: as.reverse.map .word, counter := h, heap := h, pc := entry
     floor := b.floor } : Sym).bindAll params as

/-- What an invocation is told of a procedure checked. -/
def summary (b : ProcCert) (params : List Ir.Var) : Summary :=
  { entry := b.entry, params := params.length, results := b.results, fresh := b.fresh
    floor := b.floor }

theorem walk_proc_inv {p : Prog} {ctx : Ctx} {q : Ir.Proc} {params : List Ir.Var}
    {body scope : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.proc q params body scope) S = .ok recs) :
    walk p { ctx with procs := (q, none) :: ctx.procs } scope S = .ok recs ∨
    ∃ b entry, p.target b.entry = some entry ∧
      walk p { procs := ctx.procs, results := some b.results } body
        (bodyStart b params entry) = .ok [] ∧
      walk p { ctx with procs := (q, some (summary b params)) :: ctx.procs } scope S =
        .ok recs := by
  rw [walk] at h
  split at h
  · exact .inl h
  · rename_i b _
    split at h
    · rename_i entry target
      simp only at h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      split at h
      · rename_i empty
        simp only [List.isEmpty_iff] at empty
        subst empty
        exact .inr ⟨b, entry, target, ho, h⟩
      · cases h
    · cases h

theorem empty_models (F : Facts) (ν : Nat → U256) : ({} : Table).Models F ν :=
  fun i n get => by simp at get

theorem empty_wf : ({} : Table).WF := fun i n get => by simp at get

theorem lookup_cons_ne {α β : Type} [BEq α] [LawfulBEq α] {a k : α} {v : β}
    {l : List (α × β)} (ne : a ≠ k) : ((k, v) :: l).lookup a = l.lookup a := by
  have no : (a == k) = false := by simpa using ne
  simp only [List.lookup, no]

namespace Setting

/-- A yield: the assembly returns to where the invocation said, with the
results on top of what the procedure does not own. -/
theorem walk_yield {E : Setting} (ok : E.Ok) {ctx : Ctx} {results : List Ir.Expr} {S : Sym}
    {recs : List Record} (h : walk E.prog ctx (.yield results) S = .ok recs) :
    E.WalkOk ctx (.yield results) S recs := by
  intro ν back hidden f m s T rel sc _
  obtain ⟨k, S1, ns, S2, get, len, hns, hadv, atom, shape, same, rfl⟩ := walk_yield_inv h
  obtain ⟨ν1, t1, rfl, ext1, lt1, val1⟩ := nums_sound ok results hns rel.models rel.wf rel.vars
  obtain ⟨ν2, f2, r2, rel2, ext2, _, _⟩ := advance_sound ok false _ hadv (rel.retable ext1)
  obtain ⟨pc, target, good⟩ := sc.results k get
  have values : ns.map ν2 = results.map (·.eval E.c s.vars) :=
    (List.map_congr_left fun n mem => ext2.value (lt1 n mem)).trans val1
  have stack : f2.stack = .label back :: ((ns.map ν2).reverse.map .word ++ hidden.stack) := by
    rw [rel2.stack, shape]
    simp [Entry.val, List.map_reverse]
  have step : Asm.step .unbounded E.program f2 =
      .next { f2 with pc, stack := (ns.map ν2).reverse.map .word ++ hidden.stack } := by
    simp only [Asm.step, program_atom rel2.pc atom, stack, Asm.Frame.jump, target_eq ok target]
    rfl
  have sim := good { f2 with pc, stack := (ns.map ν2).reverse.map .word ++ hidden.stack } m
    (ns.map ν2) (by rw [values, List.length_map, len]) rfl rfl rel2.under
    (by rw [rel2.counter, same]; exact rel2.heap) (rel2.base.reframe rfl rfl rfl)
  have run : (Ir.Code.yield results).run E.c s m = s.back (ns.map ν2) m := by
    rw [values]; rfl
  rw [run]
  exact r2.sim ((Reaches.step step).sim sim)

/-- The table a body starts with, under words that give its heap's node the
heap's word. -/
theorem bodyTable_models (E : Setting) (b : ProcCert) {x : U256}
    (fresh : b.fresh = true → x = 0) :
    ∃ ν, (bodyTable b).1.Models E.facts ν ∧ (bodyTable b).1.WF ∧
      (bodyTable b).2 < (bodyTable b).1.size ∧ ν (bodyTable b).2 = x := by
  obtain ⟨ν0, st0⟩ := Table.lit_step (empty_models E.facts fun _ => 0) empty_wf (F := E.facts) 0
  cases hf : b.fresh with
  | true =>
    simp only [bodyTable, hf, ↓reduceIte]
    exact ⟨ν0, st0.models, st0.wf, st0.lt, st0.value.trans (fresh hf).symm⟩
  | false =>
    simp only [bodyTable, hf, Bool.false_eq_true, ↓reduceIte]
    have st1 := Table.atom_step st0.models st0.wf x
    exact ⟨_, st1.models, st1.wf, st1.lt, st1.value⟩

/-- A frame entering a procedure is where its body's walk starts. -/
theorem bodyStart_rel {E : Setting} {b : ProcCert} {params : List Ir.Var} {entry : Nat}
    {args : List U256} {bl : Label} {hidden : Hidden} {f : Asm.Frame} {m : Ir.Machine}
    (len : args.length = params.length) (pc : f.pc = entry)
    (stack : f.stack = .label bl :: (args.reverse.map .word ++ hidden.stack))
    (floor : hidden.floor ≤ b.floor) (under : E.Under hidden f)
    (counter : f.memory.view.loadWord E.cert.frame = BitVec.ofNat 256 (m.heap - E.cert.heapBase))
    (fresh : b.fresh = true → BitVec.ofNat 256 (m.heap - E.cert.heapBase) = 0)
    (base : E.Base f m) :
    ∃ ν, E.Rel (bodyStart b params entry) ν bl hidden f m
      (Ir.Vars.bind (fun _ => 0) params args) := by
  obtain ⟨ν1, models1, wf1, lt1, value1⟩ := bodyTable_models E b fresh
  obtain ⟨ν2, agree2, models2, wf2, size2, vals2, idx2⟩ :=
    Table.atoms_step params.length (bodyTable b).1 args len models1 wf1 (F := E.facts)
  have hval : ν2 (bodyTable b).2 = BitVec.ofNat 256 (m.heap - E.cert.heapBase) :=
    (agree2 _ lt1).trans value1
  have hlt : (bodyTable b).2 < ((bodyTable b).1.atoms params.length).1.size := by omega
  let B : Sym :=
    { table := ((bodyTable b).1.atoms params.length).1
      stack := .back :: ((bodyTable b).1.atoms params.length).2.reverse.map .word
      counter := (bodyTable b).2, heap := (bodyTable b).2, pc := entry, floor := b.floor }
  have rel : E.Rel B ν2 bl hidden f m (fun _ => 0) :=
    { models := models2
      wf := wf2
      base := base
      pc := pc
      stack := by
        rw [stack]
        simp only [B, List.map_cons, Entry.val, List.cons_append, List.map_map, List.map_reverse,
          ← vals2]
        rfl
      floor := floor
      under := under
      below := by
        intro e mem
        simp only [B, List.mem_cons, List.mem_map, List.mem_reverse] at mem
        rcases mem with rfl | ⟨a, amem, rfl⟩
        · trivial
        · have := idx2 a amem
          show a < ((bodyTable b).1.atoms params.length).1.size
          omega
      vars := fun v n get => by simp [B] at get
      counterBelow := hlt
      counter := counter.trans hval.symm
      heapBelow := hlt
      heap := hval
      cells := fun o n mem => by simp [B] at mem }
  refine ⟨ν2, rel.revars (S' := bodyStart b params entry) rfl ?_⟩
  have := VarsOk.bindAll (E := E) params ((bodyTable b).1.atoms params.length).2 rel.vars
    (fun a mem => by
      have := idx2 a mem
      show a < ((bodyTable b).1.atoms params.length).1.size
      omega)
    (by have := congrArg List.length vals2; rw [List.length_map] at this; rw [this, len])
  rwa [vals2] at this

/-- The scope of a procedure: the procedures in scope run as their routines,
with the procedure `q` added as `sm` says when it was checked. -/
theorem Scoped.addProc {E : Setting} {ctx : Ctx} {s : Ir.Scope} {T : Obligations}
    {ν : Nat → U256} {n : Nat} {back : Label} {hidden : Hidden}
    (sc : E.Scoped ctx s T ν n back hidden) (q : Ir.Proc) (sm : Option Summary)
    (routine : Ir.Routine) (good : ∀ s', sm = some s' → E.ProcOk s' routine) :
    E.Scoped { ctx with procs := (q, sm) :: ctx.procs }
      { s with procs := fun q' => if q' = q then routine else s.procs q' } T ν n back hidden where
  joins := sc.joins
  loop := sc.loop
  procs := fun q' sm' get => by
    by_cases same : q' = q
    · subst same
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at get
      simp only [↓reduceIte]
      exact good sm' get
    · rw [lookup_cons_ne same] at get
      simp only [same, ↓reduceIte]
      exact sc.procs q' sm' get
  results := sc.results

/-- A procedure: checked from its entry, it runs as its routine; the code in
its scope runs as the walk of it says. -/
theorem walk_proc {E : Setting} {ctx : Ctx} {q : Ir.Proc} {params : List Ir.Var}
    {body scope : Ir.Code}
    (ihBody : ∀ ctx S recs, walk E.prog ctx body S = .ok recs → E.WalkOk ctx body S recs)
    (ihScope : ∀ ctx S recs, walk E.prog ctx scope S = .ok recs → E.WalkOk ctx scope S recs)
    {S : Sym} {recs : List Record} (h : walk E.prog ctx (.proc q params body scope) S = .ok recs) :
    E.WalkOk ctx (.proc q params body scope) S recs := by
  intro ν back hidden f m s T rel sc recOk
  let routine : Ir.Routine := fun args back m =>
    body.run E.c { vars := Ir.Vars.bind (fun _ => 0) params args, procs := s.procs, back } m
  show E.Sim f (scope.run E.c
    { s with procs := fun q' => if q' = q then routine else s.procs q' } m)
  rcases walk_proc_inv h with hs | ⟨b, entry, target, hb, hs⟩
  · exact ihScope _ _ _ hs ν back hidden f m _ T rel
      (sc.addProc q none routine fun _ no => by cases no) recOk
  · have good : E.ProcOk (summary b params) routine := by
      refine ⟨entry, target, ?_⟩
      intro args back' bl hidden' f' m' len backOk pc stack floor under counter fresh base
      obtain ⟨ν', rel'⟩ :=
        bodyStart_rel (b := b) len pc stack floor under counter fresh base
      exact ihBody _ _ _ hb ν' bl hidden' f' m'
        { vars := Ir.Vars.bind (fun _ => 0) params args, procs := s.procs, back := back' }
        (fun _ _ _ => .failed) rel'
        { joins := fun _ _ get => by cases get
          loop := fun _ get => by cases get
          procs := sc.procs
          results := fun k get => by
            simp only [Option.some.injEq] at get
            subst get
            exact backOk }
        (fun _ mem => by cases mem)
    exact ihScope _ _ _ hs ν back hidden f m _ T rel
      (sc.addProc q (some (summary b params)) routine fun s' get => by
        simp only [Option.some.injEq] at get
        subst get
        exact good) recOk

end Setting

end Omegyu.Compile.Emit.Check
