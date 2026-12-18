import Omegyu.Compile.Emit.Law.Meet

/-!
# Join points

`walk_join`: a join point's scope runs with the jumps to it obliged to run
its body. Every jump the scope's walk records for it lands at the state
`meet` found, from where the body's walk holds; the other jumps keep their
obligations.

Mutations of `Check.lean`, each made, seen to be rejected here and undone
on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| a join point does not check that its jumps go to one label | `walk_join_inv` |
-/

namespace Omegyu.Compile.Emit.Check

open Omegyu Omegyu.Evm

/-- The context in which a join point's scope is walked. -/
def joinCtx (ctx : Ctx) (j : Ir.Join) (params : List Ir.Var) (S : Sym) : Ctx :=
  { ctx with
    joins := (j, { id := ctx.landings, height := S.stack.length, params := params.length
                   size := S.table.size }) :: ctx.joins
    landings := ctx.landings + 1 }

theorem walk_join_inv {p : Prog} {ctx : Ctx} {j : Ir.Join} {params : List Ir.Var}
    {body scope : Ir.Code} {S : Sym} {recs : List Record}
    (h : walk p ctx (.join j params body scope) S = .ok recs) :
    ∃ o, walk p (joinCtx ctx j params S) scope S = .ok o ∧
      let mine := o.filter (·.id == ctx.landings)
      let others := o.filter fun r => !(r.id == ctx.landings)
      (mine = [] ∧ recs = others) ∨
      ∃ landed B b, (∀ r ∈ mine, p.target r.label = some landed) ∧
        meet S mine params landed = .ok B ∧
        walk p { ctx with landings := ctx.landings + 1 } body B = .ok b ∧ recs = others ++ b := by
  rw [walk] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  refine ⟨o, ho, ?_⟩
  simp only [List.partition_eq_filter_filter] at h
  split at h
  · rename_i none
    exact .inl ⟨none, (Except.ok.inj h).symm⟩
  · split at h
    · rename_i same
      split at h
      · rename_i landed target
        obtain ⟨B, hB, h⟩ := bind_eq_ok h
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        refine .inr ⟨landed, B, b, ?_, hB, hb, (Except.ok.inj h).symm⟩
        intro r mem
        simp only [List.all_eq_true, beq_iff_eq] at same
        rw [same r mem]
        exact target
      · cases h
    · cases h

namespace Setting

/-- A join point: its scope runs with the jumps to it landing at the
state `meet` found, from where its body runs as the join point's target. -/
theorem walk_join {E : Setting} {ctx : Ctx} {j : Ir.Join} {params : List Ir.Var}
    {body scope : Ir.Code}
    (ihBody : ∀ ctx S recs, walk E.prog ctx body S = .ok recs → E.WalkOk ctx body S recs)
    (ihScope : ∀ ctx S recs, walk E.prog ctx scope S = .ok recs → E.WalkOk ctx scope S recs)
    {S : Sym} {recs : List Record}
    (h : walk E.prog ctx (.join j params body scope) S = .ok recs) :
    E.WalkOk ctx (.join j params body scope) S recs := by
  intro ν back hidden f m s T rel sc recOk
  obtain ⟨o, ho, h⟩ := walk_join_inv h
  let target : Ir.Target := fun args m => body.run E.c { s with vars := s.vars.bind params args } m
  let s' : Ir.Scope := { s with joins := fun i => if i = j then target else s.joins i }
  let T' : Obligations := fun i vals m =>
    if i = ctx.landings then target (argsOf params.length vals) m else T i vals m
  have sc' : E.Scoped (joinCtx ctx j params S) s' T' ν S.table.size back hidden :=
    { joins := fun j' l get => by
        by_cases same : j' = j
        · subst same
          simp only [joinCtx, List.lookup, beq_self_eq_true, Option.some.injEq] at get
          subst get
          refine ⟨Nat.lt_succ_self _, fun vals m => ?_⟩
          simp [T', s']
        · have no : (j' == j) = false := by simpa using same
          simp only [joinCtx, List.lookup, no] at get
          obtain ⟨lt, good⟩ := sc.joins j' l get
          refine ⟨Nat.lt_succ_of_lt lt, fun vals m => ?_⟩
          simp only [T', s', Nat.ne_of_lt lt, same, ↓reduceIte]
          exact good vals m
      loop := fun l get => by
        obtain ⟨lt, idx, good⟩ := sc.loop l get
        refine ⟨Nat.lt_succ_of_lt lt, idx, fun ws rest m len height => ?_⟩
        simp only [T', s', Nat.ne_of_lt lt, ↓reduceIte]
        exact good ws rest m len height
      procs := sc.procs
      results := sc.results }
  have run : (Ir.Code.join j params body scope).run E.c s m = scope.run E.c s' m := rfl
  rw [run]
  refine ihScope _ _ _ ho ν back hidden f m s' T' rel sc' fun r mem => ?_
  by_cases mine : r.id = ctx.landings
  · -- A jump to this join point lands where its body starts.
    have rmine : r ∈ o.filter (·.id == ctx.landings) := List.mem_filter.mpr ⟨mem, by simp [mine]⟩
    rcases h with ⟨none, _⟩ | ⟨landed, B, b, targets, hB, hb, rfl⟩
    · rw [none] at rmine; cases rmine
    refine ⟨landed, targets r rmine, fun ν' f' m' agree lands => ?_⟩
    obtain ⟨νB, agreeB, leB, relB⟩ :=
      meet_spec hB rmine rel.models rel.wf rel.vars rel.floor agree lands
    have run' : T' r.id (r.stack.map (Entry.val ν' back)) m' =
        body.run E.c
          { s with vars := s.vars.bind params (argsOf params.length
            (r.stack.map (Entry.val ν' back))) } m' := by
      simp only [T', mine, ↓reduceIte]
      rfl
    rw [run']
    have scB : E.Scoped { ctx with landings := ctx.landings + 1 }
        { s with vars := s.vars.bind params (argsOf params.length
          (r.stack.map (Entry.val ν' back))) } T ν S.table.size back hidden :=
      { joins := fun j' l get => by
          obtain ⟨lt, good⟩ := sc.joins j' l get
          exact ⟨Nat.lt_succ_of_lt lt, good⟩
        loop := fun l get => by
          obtain ⟨lt, idx, good⟩ := sc.loop l get
          exact ⟨Nat.lt_succ_of_lt lt, idx, good⟩
        procs := sc.procs
        results := sc.results }
    exact (ihBody _ _ _ hb).apply (Reaches.refl _ _) relB agreeB leB scB
      fun r' mem' => recOk r' (List.mem_append_right _ mem')
  · -- A jump elsewhere lands as before.
    have other : r ∈ recs := by
      have rothers : r ∈ o.filter fun r => !(r.id == ctx.landings) :=
        List.mem_filter.mpr ⟨mem, by simp [mine]⟩
      rcases h with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
      · exact rothers
      · exact List.mem_append_left _ rothers
    exact (recOk r other).reobligate (by simp only [T', mine, ↓reduceIte])

end Setting

end Omegyu.Compile.Emit.Check
