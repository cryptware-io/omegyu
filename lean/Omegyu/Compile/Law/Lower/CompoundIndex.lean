import Omegyu.Compile.Law.Codec.Load
import Omegyu.Compile.Law.Lower.Allocate

/-!
# Fixed arrays at an index known when the code runs

The code of a fixed array's value at an index that is not a literal
copies the array's leaves to memory it allocates, then reads the value's
leaves from there when the index is below the count, and panics with
`0x32` from the count on, as the source fails (`index_var_sat`).  An
allocation without room below `heapLimit` ends the run with `Panic(0x41)`,
with the failed request proved too large (`Final`). Captured values survive the
allocation and copy because writes start at the old heap.  Before converting the copy size to a word,
`needsSpace` rules out copies larger than the heap. `counted` rejects
counts that the run-time comparison cannot represent.

Mutation, on a scratch copy of `index`: the code comparing an index known
when it runs with `n + 1` instead of the count is rejected by
`index_var_sat`. Omitting `needsSpace` or passing the word count as bytes
broke the unfolding step of both `index_var_sat` and `update_var_sat`.
The unmodified copies check.
-/

namespace Omegyu.Compile.Sim

open LowerM

theorem eval_lt_lit (c : Ir.Context) (ρ : Ir.Vars) {e : Ir.Expr} {n : Nat} (count : n < 2 ^ 256) :
    (Ir.Expr.bin .lt e (lit n)).eval c ρ = Ir.ofBool (decide ((e.eval c ρ).toNat < n)) := by
  simp only [Ir.Expr.eval, Ir.Op2.eval, lit, BitVec.lt_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt count]

namespace Setting

variable {S : Setting}

/-- The value of a fixed array at an index known when the code runs. -/
theorem index_var_sat {Γ : Pairs Ty.denote Words} {g : Lowering} {a : Ty} {n : Nat}
    {pos : 0 < n} {vs : (Ty.vector a n pos).denote} {j : U256} {ws : List Ir.Expr}
    {i : Ir.Expr}
    (mv : ⟨.vector a n pos, vs, ws⟩ ∈ Γ) (mi : ⟨.u256, j, [i]⟩ ∈ Γ)
    (notLit : ∀ k, i ≠ .lit k) (below : Below Γ g.nextVar)
    {use : Use} {P : a.denote → State → Prop}
    {K : a.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (index a.size n ws i use) g fun code g' =>
      S.Runs Γ g'.scratch code
        (fun st => ∀ r, (BinOp.index (p := pos)).eval vs j = .ok r → P r st)
        fun st => ((BinOp.index (p := pos)).eval vs j).bind (K · st) := by
  have unfolded : index a.size n ws i use =
    counted n (needsSpace (32 * ws.length) <| named i fun i =>
      allocate (lit (32 * ws.length)) fun p => do
        let found ← loadAt (.bin .add p (times i (32 * a.size))) a.size use
        return storeAt p ws (.branch (.bin .lt i (lit n)) found (.panic 0x32))) := by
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
  refine loadAt_sat a.size _ fun g₃ le₃ next₃ => ?_
  have sub : ∀ p ∈ Γ, p ∈ (⟨.u256, j, [] ++ i' :: []⟩ :: Γ) := fun _ mem =>
    List.mem_cons_of_mem _ mem
  have readsVars : Reads g₃.nextVar ((List.range' g₂.nextVar a.size).map .var) := by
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
  have length : ws.length = n * a.size := by simpa using leaves.1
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
  · have none : vs.1[j.toNat]? = none := List.getElem?_eq_none (by rw [vs.2]; omega)
    have missing : (BinOp.index (p := pos)).eval vs j = .error (.panic 0x32) := by
      simp only [BinOp.eval, none]
      rfl
    simp only [out, decide_false, ne_eq]
    rw [ite_eq_right (by decide), missing]
    exact final_panic _ _
  have lt := Decidable.of_not_not out
  have inside : j.toNat < vs.1.length := by rw [vs.2]; exact lt
  have found : (BinOp.index (p := pos)).eval vs j = .ok vs.1[j.toNat] := by
    simp only [BinOp.eval, List.getElem?_eq_getElem inside]
    rfl
  simp only [lt, decide_true, ne_eq]
  rw [ite_eq_left (by decide), found]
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
  have readsAddr : Reads g₂.nextVar
      [.bin .add (.var g₁.nextVar) (times i' (32 * a.size))] :=
    Reads.bin (Reads.var (by rw [next₂]; exact Nat.lt_succ_self _))
      (Codec.Reads.times (readsI.mono (by rw [next₂]; exact Nat.le_succ _)) _)
  have above : ∀ v ∈ List.range' g₂.nextVar a.size, g₂.nextVar ≤ v := fun v mem =>
    (List.mem_range'_1.mp mem).1
  rw [run_loadsAt S.c code (List.range' g₂.nextVar a.size) _ _ _ (m.heap + 32 * (j.toNat * a.size))
    (fun g found => .inl (Nat.le_trans (heap.guarded g found) (Nat.le_add_right _ _)))
    readsAddr above
    (by
      simp only [Ir.Expr.eval, Ir.Op2.eval, ρp, scaled, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := m.heap) (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)])
    (by simp only [List.length_range']; omega)]
  have wsSame : ws.map (·.eval S.c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap))) =
      ws.map (·.eval S.c s.vars) :=
    ((below _ mv).mono le₁.vars).eval_set S.c s.vars (Nat.le_refl _) _
  have chunk : wordsAt (storedAt m.memory m.heap
      (ws.map (·.eval S.c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap)))))
      (m.heap + 32 * (j.toNat * a.size)) a.size =
        ((ws.map (·.eval S.c s.vars)).drop (j.toNat * a.size)).take a.size := by
    rw [wordsAt_storedAt _ _ _ _ _ (by simp only [List.length_map]; omega), wsSame]
  have grow : (BitVec.toNat (Ir.Expr.eval S.c s.vars (lit (32 * ws.length))) + 31) / 32 * 32 =
      32 * ws.length := by
    simp only [lit, Ir.Expr.eval, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have keep : Retains S.floor m { m with
      memory := storedAt m.memory m.heap
        (ws.map (·.eval S.c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap))))
      heap := m.heap + (BitVec.toNat (Ir.Expr.eval S.c s.vars (lit (32 * ws.length))) + 31) / 32 * 32 } := by
    refine Codec.Leaves.grow ?_ (Nat.le_add_right _ _) ?_
    · intro i _ lt
      dsimp only
      exact (storedAt_outside _ m.heap _ i (.inl lt)).symm
    · dsimp only
      rw [grow]
      unfold heapLimit at room
      omega
  refine runs vs.1[j.toNat] bound _ st _ ?_ ?_ (World.machine world rfl rfl rfl rfl rfl)
    (hold _ found) (scope.later keep)
  · refine Env.cons ?_ (keep.env
      ((Env.set env below₁ (Nat.le_refl _) _).bind (below₁.mono le₂.vars) above _))
    refine rep_bind List.nodup_range' (by simp [wordsAt]) ?_
    simp only [List.length_range']
    rw [chunk]
    have value := leaves_index leaves lt
    rw [List.map_take, List.map_drop] at value
    exact keep _ _ _ value
  · refine ⟨?_, ?_, fun cells found => ?_⟩ <;> dsimp only <;> rw [grow]
    · have := heap.low
      omega
    · unfold heapLimit at room
      omega
    · have := heap.guarded cells found
      omega

end Setting

end Omegyu.Compile.Sim
