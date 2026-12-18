import Omegyu.Compile.Law.Lower.CompoundIndex

/-!
# Fixed arrays with a value replaced at an index known when the code runs

The code of a fixed array with the value at an index that is not a literal
replaced copies the array's leaves to memory it allocates, stores the new
value's leaves over the value's at the index when it is below the count,
then reads all the leaves back (`update_var_sat`); from the count on it
panics with `0x32`, as the source fails.  The premises are those of
`index_var_sat`.  `index_sat` and `update_sat` take an index that is a
literal or not. `update_ok` composes all three operands in source order.
Both `index_var_sat` and `update_var_sat` reject changing the runtime
bound to `n + 1` in the lowering code. Both original copies check.

Mutation, on a scratch copy of `update`: the new value's leaves stored a
word past their place (`plus (.bin .add p (times i (32 * size))) 32`) are
rejected by `update_var_sat`, although a run that exhausts the heap is
accepted: with the proof adapted to the mutant's addresses, the
allocation, the panics and the heap go through and only the leaves read
back fail.  The unmutated copy checks.
-/

namespace Omegyu.Compile.Sim

open LowerM

namespace Setting

variable {S : Setting}

/-- A fixed array with the value at an index known when the code runs
replaced. -/
theorem update_var_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {a : Ty} {n : Nat}
    {pos : 0 < n} {vs : (Ty.vector a n pos).denote} {j : U256} {v : a.denote}
    {ws xs : List Ir.Expr} {i : Ir.Expr}
    (mv : ⟨.vector a n pos, vs, ws⟩ ∈ Γ)
    (mi : ⟨.u256, j, [i]⟩ ∈ Γ) (mx : ⟨a, v, xs⟩ ∈ Γ) (notLit : ∀ k, i ≠ .lit k)
    (below : Below Γ g.nextVar) {use : Use} {P : (Ty.vector a n pos).denote → State → Prop}
    {K : (Ty.vector a n pos).denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (update a.size n ws i xs use) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ r, updated vs j v = .ok r → P r st)
        fun st => (updated vs j v).bind (K · st) := by
  have unfolded : update a.size n ws i xs use =
    counted n (needsSpace (32 * ws.length) <| named i fun i =>
      allocate (lit (32 * ws.length)) fun p => do
        let read ← loadAt p ws.length use
        return storeAt p ws (.branch (.bin .lt i (lit n))
          (storeAt (.bin .add p (times i (32 * a.size))) xs read) (.panic 0x32))) := by
    cases i with
    | lit k => exact absurd rfl (notLit k)
    | _ => rfl
  rw [unfolded]
  refine Sat.counted' fun count => ?_
  refine needsSpace_sat fun bytes => ?_
  refine named_sat (pre := []) (post := []) mi below fun i' g₁ le₁ below₁ => ?_
  have allocated : ∀ f, allocate (lit (32 * ws.length)) f = (do
      let p ← freshVar
      return .alloc p (lit (32 * ws.length)) (.branch (overruns (.var p) (lit (32 * ws.length)))
        (.limit .allocation (.var p) (lit (32 * ws.length))) (← f (.var p)))) := fun _ => rfl
  rw [allocated]
  refine Sat.bind (Sat.freshVar_le fun g₂ le₂ next₂ => Sat.bind (Sat.bind ?_))
  refine loadAt_sat ws.length _ fun g₃ le₃ next₃ => ?_
  have sub : ∀ p ∈ Γ, p ∈ (⟨.u256, j, [] ++ i' :: []⟩ :: Γ) := fun _ mem =>
    List.mem_cons_of_mem _ mem
  have readsVars : Reads g₃.nextVar ((List.range' g₂.nextVar ws.length).map .var) := by
    intro w mem u free
    obtain ⟨v, inRange, rfl⟩ := List.mem_map.mp mem
    simp only [Ir.Expr.free, List.mem_singleton] at free
    subst free
    rw [List.mem_range'_1] at inRange
    rw [next₃]
    exact inRange.2
  refine ((ok.weaken sub).mono (le₁.trans (le₂.trans le₃)) _ g₃ (.refl _) readsVars).mono
    fun code g₄ runs => Sat.pure' (Sat.pure' ?_)
  intro bound s st m env heap world hold scope
  simp only [Ir.Code.run]
  have envΓ : Env S.c Γ s.vars m S.floor := env.tail
  have word : i'.eval S.c s.vars = j := by
    have := env.word (τ := .u256) rfl (v := j) (e := i') List.mem_cons_self
    simpa only [wordOf_uint, BitVec.setWidth_eq] using this
  have leaves : Leaves m.memory S.floor m.heap (.vector a n pos) vs (ws.map (·.eval S.c s.vars)) :=
    envΓ _ mv
  have value : Leaves m.memory S.floor m.heap a v (xs.map (·.eval S.c s.vars)) := envΓ _ mx
  have length : ws.length = n * a.size := by simpa using leaves.1
  have width : xs.length = a.size := by
    simpa using Leaves.length a v _ value
  have high := heap.high
  have ρp : (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap)) g₁.nextVar =
      BitVec.ofNat 256 m.heap := by simp [Ir.Vars.set]
  have heapNat : (BitVec.ofNat 256 m.heap).toNat = m.heap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases over : Ir.Expr.eval S.c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap))
      (overruns (Ir.Expr.var g₁.nextVar) (lit (32 * ws.length))) ≠ 0
  · rw [ite_eq_left over]
    left
    exact Codec.overruns_exceeds _ _ _ _ over
  rw [ite_eq_right over]
  have room := overruns_zero S.c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap))
    (p := g₁.nextVar) (K := 32 * ws.length) (by rw [ρp, heapNat]; exact high)
    (Decidable.of_not_not over)
  rw [ρp, heapNat, Nat.mod_eq_of_lt (by omega)] at room
  rw [run_storeAt S.c _ _ ws (.var g₁.nextVar) _ m.heap heap.guarded
    (by simp only [Ir.Expr.eval, ρp, heapNat]) (by omega)]
  simp only [Ir.Code.run]
  have readsI : Reads g₁.nextVar [i'] := below₁ _ List.mem_cons_self
  have iSame : i'.eval S.c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap)) = j := by
    have := readsI.eval_set S.c s.vars (Nat.le_refl _) (BitVec.ofNat 256 m.heap)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
    rw [this, word]
  rw [eval_lt_lit S.c _ count, iSame]
  by_cases out : ¬j.toNat < n
  · have missing : updated vs j v = .error (.panic 0x32) := by
      simp only [updated, out, ite_false]
      rfl
    simp only [out, decide_false, ne_eq]
    rw [ite_eq_right (by decide), missing]
    exact final_panic _ _
  have lt := Decidable.of_not_not out
  have replaced : updated vs j v = .ok ⟨vs.1.set j.toNat v, by simp [vs.2]⟩ := by
    simp only [updated, lt, ite_true]
    rfl
  simp only [lt, decide_true, ne_eq]
  rw [ite_eq_left (by decide), replaced]
  have js : j.toNat * a.size + a.size ≤ n * a.size := by
    have := Nat.mul_le_mul_right a.size lt
    rwa [Nat.succ_mul] at this
  have small : 32 * a.size < 2 ^ 256 := by
    have : a.size ≤ n * a.size := by
      have := Nat.mul_le_mul_right a.size pos
      rwa [Nat.one_mul] at this
    omega
  have scaled : (times i' (32 * a.size)).eval S.c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap))
      = BitVec.ofNat 256 (32 * (j.toNat * a.size)) := by
    apply BitVec.eq_of_toNat_eq
    rw [eval_times _ _ _ small, iSame, BitVec.toNat_ofNat, Nat.mul_left_comm]
  rw [run_storeAt S.c _ _ xs (.bin .add (.var g₁.nextVar) (times i' (32 * a.size))) _
    (m.heap + 32 * (j.toNat * a.size))
    (fun g found => Nat.le_trans (heap.guarded g found) (Nat.le_add_right _ _))
    (by
      simp only [Ir.Expr.eval, Ir.Op2.eval, ρp, scaled, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := m.heap) (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)])
    (by omega)]
  have above : ∀ u ∈ List.range' g₂.nextVar ws.length, g₂.nextVar ≤ u := fun u mem =>
    (List.mem_range'_1.mp mem).1
  rw [run_loadsAt S.c code (List.range' g₂.nextVar ws.length) _ _ _ m.heap
    (fun g h => .inl (heap.guarded g h)) (Reads.var (by rw [next₂]; exact Nat.lt_succ_self _)) above
    (by simp only [Ir.Expr.eval, ρp, heapNat]) (by simp only [List.length_range']; omega)]
  have readsW : Reads g₁.nextVar ws := (below _ mv).mono le₁.vars
  have readsX : Reads g₁.nextVar xs := (below _ mx).mono le₁.vars
  have together : wordsAt (storedAt (storedAt m.memory m.heap
      (ws.map (·.eval S.c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap)))))
      (m.heap + 32 * (j.toNat * a.size))
      (xs.map (·.eval S.c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap))))) m.heap
      ws.length =
        (ws.take (j.toNat * a.size) ++ xs ++ ws.drop ((j.toNat + 1) * a.size)).map
          (·.eval S.c s.vars) := by
    have over := wordsAt_storedAt_over m.memory m.heap (j.toNat * a.size)
      (ws.map (·.eval S.c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap))))
      (xs.map (·.eval S.c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap))))
      (by simp only [List.length_map]; omega)
    rw [List.length_map] at over
    rw [over, readsW.eval_set S.c s.vars (Nat.le_refl _),
      readsX.eval_set S.c s.vars (Nat.le_refl _),
      List.map_append, List.map_append, List.map_take, List.map_drop, List.length_map, width,
      Nat.succ_mul]
  have grow : (BitVec.toNat (Ir.Expr.eval S.c s.vars (lit (32 * ws.length))) + 31) / 32 * 32 =
      32 * ws.length := by
    simp only [lit, Ir.Expr.eval, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have keep : Retains S.floor m { m with
      memory := storedAt (storedAt m.memory m.heap
        (ws.map (·.eval S.c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap)))))
        (m.heap + 32 * (j.toNat * a.size))
        (xs.map (·.eval S.c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap))))
      heap := m.heap + (BitVec.toNat (Ir.Expr.eval S.c s.vars (lit (32 * ws.length))) + 31) / 32 * 32 } := by
    refine Codec.Leaves.grow ?_ (Nat.le_add_right _ _) ?_
    · intro i _ lt
      dsimp only
      rw [storedAt_outside _ (m.heap + 32 * (j.toNat * a.size)) _ i (.inl (by omega))]
      exact (storedAt_outside _ m.heap _ i (.inl lt)).symm
    · dsimp only
      rw [grow]
      unfold heapLimit at room
      omega
  refine runs _ bound _ st _ ?_ ?_ (World.machine world rfl rfl rfl rfl rfl)
    (hold _ replaced) (scope.later keep)
  · refine Env.cons ?_ (keep.env
      ((Env.set env below₁ (Nat.le_refl _) _).bind (below₁.mono le₂.vars) above _))
    refine rep_bind List.nodup_range' (by simp [wordsAt]) ?_
    simp only [List.length_range']
    rw [together]
    exact keep _ _ _ (leaves_update leaves value lt)
  · refine ⟨?_, ?_, fun cells found => ?_⟩ <;> dsimp only <;> rw [grow]
    · have := heap.low
      omega
    · unfold heapLimit at room
      omega
    · have := heap.guarded cells found
      omega

/-- The value of a fixed array at an index, both source variables. -/
theorem index_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {a : Ty} {n : Nat}
    {pos : 0 < n} {vs : (Ty.vector a n pos).denote} {j : U256} {ws : List Ir.Expr}
    {i : Ir.Expr}
    (mv : ⟨.vector a n pos, vs, ws⟩ ∈ Γ) (mi : ⟨.u256, j, [i]⟩ ∈ Γ) (below : Below Γ g.nextVar)
    {use : Use} {P : a.denote → State → Prop}
    {K : a.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (index a.size n ws i use) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ r, (BinOp.index (p := pos)).eval vs j = .ok r → P r st)
        fun st => ((BinOp.index (p := pos)).eval vs j).bind (K · st) := by
  by_cases known : ∃ k, i = .lit k
  · obtain ⟨k, rfl⟩ := known
    exact index_lit_sat mv (fun _ _ env => Env.lit env mi) below ok
  · exact index_var_sat mv mi (fun k same => known ⟨k, same⟩) below ok

/-- A fixed array with the value at an index replaced, all source
variables. -/
theorem update_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {a : Ty} {n : Nat}
    {pos : 0 < n} {vs : (Ty.vector a n pos).denote} {j : U256} {v : a.denote}
    {ws xs : List Ir.Expr} {i : Ir.Expr}
    (mv : ⟨.vector a n pos, vs, ws⟩ ∈ Γ)
    (mi : ⟨.u256, j, [i]⟩ ∈ Γ) (mx : ⟨a, v, xs⟩ ∈ Γ) (below : Below Γ g.nextVar) {use : Use}
    {P : (Ty.vector a n pos).denote → State → Prop}
    {K : (Ty.vector a n pos).denote → State → Except Failure (S.β × State)}
    (ok : S.UseOk Γ g use P K) :
    Sat (update a.size n ws i xs use) g fun code g' =>
      S.Runs Γ g'.scratch code (fun st => ∀ r, updated vs j v = .ok r → P r st)
        fun st => (updated vs j v).bind (K · st) := by
  by_cases known : ∃ k, i = .lit k
  · obtain ⟨k, rfl⟩ := known
    exact update_lit_sat mv (fun _ _ env => Env.lit env mi) mx below ok
  · exact update_var_sat mv mi mx (fun k same => known ⟨k, same⟩) below ok

/-- Evaluate the array, index and replacement in order, including when
an earlier operand fails or the index is out of bounds. -/
theorem update_ok {Γ : Pairs Ty.denote Words} {a : Ty} {n : Nat} {pos : 0 < n}
    {v₁ : Expr Ty.denote (.vector a n pos)} {v₂ : Expr Words (.vector a n pos)}
    {i₁ : Expr Ty.denote .u256} {i₂ : Expr Words .u256} {x₁ : Expr Ty.denote a} {x₂ : Expr Words a}
    (okv : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' v₁ v₂)
    (oki : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' i₁ i₂)
    (okx : ∀ Γ', (∀ p ∈ Γ, p ∈ Γ') → S.ExprOk Γ' x₁ x₂) :
    S.ExprOk Γ (.update v₁ i₁ x₁) (.update v₂ i₂ x₂) := by
  intro g use P K tail ready below ok
  simp only [expr]
  refine (seq_ok okv oki ready below _
    (fun vs j st => ∀ v, x₁.eval S.ctx = .ok v → ∀ r, updated vs j v = .ok r → P r st)
    (fun vs j st => (x₁.eval S.ctx).bind fun v => (updated vs j v).bind (K · st))
    fun Γ' g' vs j ws is mv mi sub below' le => ?_).mono fun code g' runs =>
      runs.conv (fun st hold vs hv j hj v hx r hr => hold r ?_) fun st _ => ?_
  · refine okx Γ' sub g' _ (fun v st => ∀ r, updated vs j v = .ok r → P r st)
      (fun v st => (updated vs j v).bind (K · st)) false (ready.mono le) below' ?_
    intro xs g₂ le₂ reads
    refine Sat.forall (someOf a) fun v => Sat.bind (oneWord_sat fun i hi => ?_)
    subst hi
    exact update_sat (List.mem_cons_of_mem _ mv) (List.mem_cons_of_mem _ mi)
      List.mem_cons_self (Below.cons reads (below'.mono le₂.vars))
      ((ok.mono (le.trans le₂)).weaken fun p mem => List.mem_cons_of_mem _ (sub p mem))
  · rw [eval_update]
    simp only [hv, hj, hx]
    exact hr
  · rw [eval_update]
    cases v₁.eval S.ctx <;> try rfl
    cases i₁.eval S.ctx <;> try rfl
    cases x₁.eval S.ctx <;> rfl

end Setting

end Omegyu.Compile.Sim
