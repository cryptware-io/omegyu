import Omegyu.Compile.Law.Lower.LoopTurns

/-!
# Loops

`Setting.loop_ok`: the code of a loop runs as the loop does, given that
the code of its count and its start do and the code of its body does in
the setting of a turn (`Setting.looping`), whatever the next turn does.
The loop's state and captured variables can
point into memory. Each turn preserves them through `Retains`, so the
invariant still holds when the next turn starts on a different machine.
The loop's state has as many words as
its type (`Leaves.length`),
so that its words are what its state variables are bound to.

The proof is `turns_good` with `LoopNext`: continuing the loop from its
`i`-th turn with `n` left runs as the rest of the loop does.  The code
after the loop is that with no turns left; a turn keeps it, since the
turn's code continues (`continue_`) with the next turn, which does as
`LoopNext` says.

Mutations the proof rejects, on 2026-12-13, made to a copy of `stmt` with
the proof's text unchanged (the copy unchanged passes):

| Change | Rejected by |
|---|---|
| the loop runs one turn more (`.bin .add count (lit 1)`) | `loop_ok`, at `turns_good` |
| a turn reads the start's words, not the state's variables | `loop_ok`, at `okb` |
-/

namespace Omegyu.Compile.Sim

open LowerM

namespace Setting

variable {S : Setting} {ι : Operand}

/-- A loop: the code of its count and start, then the loop, whose turn is
the code of the body and whose code after it is the continuation's. -/
theorem loop_ok {Γ : Pairs Ty.denote Words} {σ : Ty} {n₁ : Expr Ty.denote .u256}
    {n₂ : Expr Words .u256} {i₁ : Expr Ty.denote σ} {i₂ : Expr Words σ}
    {b₁ : Ty.denote .u256 → σ.denote → Stmt Ty.denote ι σ}
    {b₂ : Words .u256 → Words σ → Stmt Words ι σ}
    (okn : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' n₁ n₂)
    (oki : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' i₁ i₂)
    (okb : ∀ (N : Ir.Target → Ir.Machine → Prop) i x acc y Γ',
      (∀ p ∈ (⟨σ, acc, y⟩ :: ⟨.u256, i, x⟩ :: Γ : Pairs Ty.denote Words), p ∈ Γ') →
        (S.looping N).StmtOk Γ' (b₁ i acc) (b₂ x y) true)
    (Γ' : Pairs Ty.denote Words) (sub : ∀ p ∈ Γ, p ∈ Γ') (tail : Bool) :
    S.StmtOk Γ' (.loop n₁ i₁ b₁) (.loop n₂ i₂ b₂) tail := by
  intro g use P K ready below ok
  simp only [stmt]
  refine (okn Γ' sub g _
    (fun count st => ∀ start, i₁.eval S.ctx = .ok start → S.LoopPre b₁ P count.toNat 0 start st)
    (fun count st => (i₁.eval S.ctx).bind fun start => S.LoopRest b₁ K count.toNat 0 start st)
    false ready below ?_).mono fun code g' runs => runs.conv ?_ ?_
  · intro ns g₁ le₁ readsN
    refine Sat.forall 0 fun count => ?_
    have sub₁ : ∀ p ∈ Γ, p ∈ (⟨.u256, count, ns⟩ :: Γ' : Pairs Ty.denote Words) :=
      fun p mem => List.mem_cons_of_mem _ (sub p mem)
    have below₁ : Below (⟨.u256, count, ns⟩ :: Γ') g₁.nextVar :=
      Below.cons readsN (below.mono le₁.vars)
    refine (oki _ sub₁ g₁ _ (fun start st => S.LoopPre b₁ P count.toNat 0 start st)
      (fun start st => S.LoopRest b₁ K count.toNat 0 start st)
      false (ready.mono le₁) below₁ ?_).mono
      fun code g' runs => runs
    intro starts g₂ le₂ readsS
    refine Sat.forall (someOf σ) fun start => ?_
    have below₂ : Below (⟨σ, start, starts⟩ :: ⟨.u256, count, ns⟩ :: Γ') g₂.nextVar :=
      Below.cons readsS (below₁.mono le₂.vars)
    refine Sat.bind (oneWord_sat fun cw hc => ?_)
    subst hc
    refine Sat.bind (Sat.freshVar_le fun g₃ le₃ next₃ => ?_)
    refine Sat.bind (Sat.freshVars_le fun g₄ le₄ next₄ => ?_)
    have le₀₄ : g.Le g₄ := ((le₁.trans le₂).trans le₃).trans le₄
    have fresh : ∀ v ∈ List.range' g₃.nextVar σ.size, g₂.nextVar + 1 ≤ v ∧ v < g₄.nextVar := by
      intro v mem
      rw [List.mem_range'_1] at mem
      unfold Ir.Var at next₃ next₄ ⊢
      omega
    have nodup : (List.range' g₃.nextVar σ.size).Nodup := List.nodup_range'
    have readsState : Reads g₄.nextVar ((List.range' g₃.nextVar σ.size).map .var) := by
      intro w mem u free
      obtain ⟨v, inn, rfl⟩ := List.mem_map.mp mem
      simp only [Ir.Expr.free, List.mem_singleton] at free
      exact free ▸ (fresh v inn).2
    refine Sat.bind ((sat_withLe (Sat.forall ((0 : Nat), (0 : Nat), someOf σ)
      fun (q : Nat × Nat × σ.denote) =>
        okb (S.LoopNext b₁ P K q.1 (q.2.1 + 1)) (BitVec.ofNat 256 q.2.1) [.var g₂.nextVar] q.2.2
          ((List.range' g₃.nextVar σ.size).map .var)
          (⟨σ, q.2.2, (List.range' g₃.nextVar σ.size).map .var⟩ ::
            ⟨.u256, BitVec.ofNat 256 q.2.1, [.var g₂.nextVar]⟩ :: ⟨σ, start, starts⟩ ::
            ⟨.u256, count, [cw]⟩ :: Γ')
          (fun p mem => ?_) g₄
          (fun ws => pure (.continue_ ws))
          (S.LoopPre b₁ P q.1 (q.2.1 + 1)) (S.LoopRest b₁ K q.1 (q.2.1 + 1))
          ⟨(ready.mono le₀₄).1, (ready.mono le₀₄).2, (ready.mono le₀₄).3⟩ ?_ ?_)).mono
      fun turn g₅ ⟨le₅, runsB⟩ => ?_)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_cons_self
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub p mem))))
    · have := le₄.vars
      refine Below.cons readsState (Below.cons (Reads.var ?_) (below₂.mono ?_))
      · unfold Ir.Var at next₃ this
        omega
      · unfold Ir.Var at next₃ this
        omega
    · intro ws g₆ _ _
      refine Sat.pure' fun v => ?_
      intro _ s st m env heap world hold scope
      exact (scope m Retains.refl).2 _ v st (env _ List.mem_cons_self) heap world hold
    refine Sat.bind ((sat_withLe (ok _ g₅ (le₀₄.trans le₅) (readsState.mono le₅.vars))).mono
      fun after g₆ ⟨le₆, runsA⟩ => Sat.pure' ?_)
    intro bound s₀ st m₀ env heap world hold scope
    have counted : cw.eval S.c s₀.vars = count := by
      rw [env.word rfl (List.mem_cons_of_mem _ List.mem_cons_self), wordOf_uint]
      exact BitVec.setWidth_eq count
    simp only [Ir.Code.run, counted]
    have held : ∀ (ρ : Ir.Vars) (m : Ir.Machine) acc vals, Leaves m.memory S.floor m.heap σ acc vals →
        Rep S.c (ρ.bind (List.range' g₃.nextVar σ.size) vals) m S.floor σ acc
          ((List.range' g₃.nextVar σ.size).map .var) := fun _ _ _ _ leaves =>
      rep_bind nodup (by rw [Leaves.length σ _ _ leaves, List.length_range']) leaves
    refine turns_good (fun n i T => ∀ m, Retains S.floor m₀ m → S.LoopNext b₁ P K n i T m)
      ?_ ?_ count.toNat 0 m₀ Retains.refl _ start st
      (env _ List.mem_cons_self) heap world hold
    · intro i m keep vals acc st' leaves heap' world' pre
      refine runsA acc bound _ st' m (Env.cons ?_ ?_) heap' world' pre.last (scope.later keep)
      · exact held _ _ _ _ leaves
      · refine ((keep.env env).mono fun p mem => ?_).bind (below.mono (le₁.trans le₂).vars) ?_ vals
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
        · intro v mem
          have far := fresh v mem
          unfold Ir.Var at far
          omega
    · intro n i T next m keep vals acc st' leaves heap' world' pre
      rw [LoopRest.turn]
      refine runsB (n, i, acc) (Nat.le_trans le₆.scratch bound) _ st' m (Env.cons ?_ ?_) heap'
        world' pre.turn (fun m' kept =>
          ⟨⟨s₀.next, scope m' (keep.trans kept)⟩, next m' (keep.trans kept)⟩)
      · exact held _ _ _ _ leaves
      refine Env.cons ?_ (((keep.env env).set below₂ (Nat.le_refl _) _).bind below₂ ?_ vals)
      · rw [rep_word rfl]
        refine ⟨_, rfl, ?_⟩
        simp only [Ir.Expr.eval, wordOf_uint, BitVec.setWidth_eq]
        rw [Inline.bind_other _ _ fun inn => by
          have far := fresh _ inn
          unfold Ir.Var at far
          omega]
        simp [Ir.Vars.set]
      · intro v mem
        have far := fresh v mem
        unfold Ir.Var at far
        omega
  · intro st pre count hn start hi
    exact LoopPre.start pre hn hi
  · intro st _
    exact (LoopRest.start n₁ i₁ K st).symm

end Setting

end Omegyu.Compile.Sim
