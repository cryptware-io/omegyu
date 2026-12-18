import Omegyu.Compile.Law.Codec.MeasureLeaf

/-!
# Measuring arrays of dynamic elements

The loop state is the end address of the prefix already counted.
The induction hypothesis can read the same input memory on every turn.
This also covers multiple elements pointing at the same buffer.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

variable {a : Ty} {fmt : Format} {c : Ir.Context} {Q : Ir.Outcome → Prop}

def Format.sequence (fmt : Format) (a : Ty) (xs : List a.denote) : Nat :=
  (xs.map (fmt.words a)).sum

def MeasureStep (c : Ir.Context) (Q : Ir.Outcome → Prop) (fmt : Format) (a : Ty)
    (ws : List Ir.Expr) (at_ : Ir.Expr) (lo : Nat)
    (x : a.denote) (ls : List U256) (B : Nat) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
    at_.eval c s.vars = BitVec.ofNat 256 B ∧ B < 2 ^ 64 ∧
    ws.map (·.eval c s.vars) = ls ∧ Leaves m.memory lo m.heap a x ls ∧
    (∀ cell, c.cells = some cell → cell.hi ≤ lo) ∧
    (B + 32 * fmt.words a x < 2 ^ 64 →
      Q (s.next [BitVec.ofNat 256 (B + 32 * fmt.words a x)] m))

/-- The only effect of measuring one element is to advance the loop
cursor, or to end with the memory panic. -/
theorem measure_continue (ih : MeasureLaw fmt a) (ws : List Ir.Expr) (at_ : Ir.Expr)
    (lo : Nat) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (oom : Sim.AllowsLimit Q)
    (reads : Sim.Reads g.nextVar ws) (dest : Sim.Reads g.nextVar [at_])
    (facts : ∀ s m, pre s m → ∃ x ls B,
      MeasureStep c Q fmt a ws at_ lo x ls B s m) :
    Sat (measure fmt a ws at_ fun next => pure (.continue_ [next])) g
      fun code _ => Does c code pre Q := by
  let ready := MeasureStep c Q fmt a ws at_ lo
  have stable (x ls B) : Stable g.nextVar (ready x ls B) := by
    rintro s m v w le ⟨pos, high, words, rest⟩
    exact ⟨Stable.eval dest _ s m v w le pos, high, Stable.evals reads _ s m v w le words, rest⟩
  refine (Sat.forall (ι := a.denote × List U256 × Nat) (a.zero, [], 0) fun u =>
    ih u.1 (c := c) (post := fun _ => Q) ws at_ u.2.1 u.2.2 lo
      (fun next => pure (.continue_ [next])) g (ready u.1 u.2.1 u.2.2)
      (fun _ => oom) (stable _ _ _) reads dest ?_ (fun _ _ _ _ => Sat.pure' ?_)).mono
        fun _ _ each s m hp => ?_
  · rintro _ _ ⟨pos, high, words, held, clear, _⟩
    exact ⟨pos, high, words, held, clear⟩
  · rintro s m ⟨⟨_, _, _, _, _, after⟩, high, pos⟩
    simp only [Ir.Code.run, List.map_cons, List.map_nil, pos]
    exact after high
  · obtain ⟨x, ls, B, h⟩ := facts s m hp
    exact each (x, ls, B) s m h

def MeasuredPrefix (fmt : Format) (a : Ty) (xs : List a.denote)
    (B : Nat) (pre : Ir.Scope → Ir.Machine → Prop) (i : Nat) (vals : List U256)
    (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  let stop := B + 32 * fmt.sequence a (xs.take i)
  vals = [BitVec.ofNat 256 stop] ∧ pre s m ∧ stop < 2 ^ 64

theorem measure_turn (ih : MeasureLaw fmt a) (xs : List a.denote) (p : Ir.Expr)
    (P B lo idx : Nat) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (oom : Sim.AllowsLimit Q)
    (lt : idx + 1 < g.nextVar) (rp : Sim.Reads idx [p])
    (eval : ∀ s m, pre s m → p.eval c s.vars = BitVec.ofNat 256 P ∧
      ArrayAt a xs m.memory lo m.heap P ∧ (∀ cell, c.cells = some cell → cell.hi ≤ lo)) :
    Sat (loadAt (itemAt p (.var idx) a.size) a.size fun ws =>
      measure fmt a ws (.var (idx + 1)) fun next => pure (.continue_ [next])) g
      fun code _ => Does c code (Turn idx [idx + 1] xs.length
        (MeasuredPrefix fmt a xs B pre) Q) Q := by
  let addr := itemAt p (.var idx) a.size
  let turn := Turn idx [idx + 1] xs.length (MeasuredPrefix fmt a xs B pre) Q
  have reads : Sim.Reads g.nextVar [addr] :=
    Reads.itemAt (rp.mono (by omega)) (Reads.var (by omega)) _
  have room (s m) (hp : turn s m) :
      ∃ s₀ i vals, i < xs.length ∧ MeasuredPrefix fmt a xs B pre i vals s₀ m ∧
        (∀ vals' m', MeasuredPrefix fmt a xs B pre (i + 1) vals' s₀ m' →
          Q (s.next vals' m')) ∧ [s.vars (idx + 1)] = vals ∧
        (addr.eval c s.vars).toNat = P + 32 + 32 * a.size * i ∧
        (addr.eval c s.vars).toNat + 32 * a.size ≤ m.heap := by
    obtain ⟨s₀, i, vals, bound, inv, _, same, at_, cursor, after⟩ := hp
    obtain ⟨ptr, held, _⟩ := eval s₀ m inv.2.1
    have ap : p.eval c s.vars = BitVec.ofNat 256 P := (Ir.Expr.eval_congr c p fun v hv =>
      same v (rp p List.mem_cons_self v hv)).trans ptr
    refine ⟨s₀, i, vals, bound, inv, after, cursor, ?_⟩
    have top := held.2.1
    have high := held.2.2.1
    have count := held.2.2.2.1
    have few := (m.memory.loadWord P).isLt
    have limit := Nat.mul_le_mul_left (32 * a.size) bound
    rw [Nat.mul_succ] at limit
    unfold addr
    rw [itemAt_eval c s.vars p (.var idx) a.size P i ap at_
      (by omega) (by omega) (by omega), toNat_lit (by omega)]
    exact ⟨rfl, by omega⟩
  refine loadAt_does (Q := fun _ => Q) addr a.size _ g turn
    (Turn.stable (by omega) (by simp; omega)) reads (fun s m hp => ?_) fun ws g' le rw => ?_
  · obtain ⟨s₀, _, _, _, inv, _, _, pos, top⟩ := room s m hp
    obtain ⟨_, arr, clear⟩ := eval s₀ m inv.2.1
    have := arr.2.2.1
    have := arr.1
    exact ⟨by omega, fun cell h => by have := clear cell h; omega⟩
  refine measure_continue ih ws _ lo g' _ oom rw (Reads.var (Nat.lt_of_lt_of_le lt le.vars)) ?_
  rintro s m ⟨hp, words⟩
  obtain ⟨s₀, i, vals, bound, inv, after, cursor, pos, _⟩ := room s m hp
  obtain ⟨_, arr, clear⟩ := eval s₀ m inv.2.1
  rw [pos] at words
  refine ⟨xs[i], _, B + 32 * fmt.sequence a (xs.take i), (List.cons.inj (cursor.trans inv.1)).1,
    inv.2.2, words, arr.2.2.2.2 i bound, clear, ?_⟩
  intro high
  apply after
  simp only [MeasuredPrefix, Format.sequence, List.take_succ_eq_append_getElem bound,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    Nat.mul_add, ← Nat.add_assoc]
  exact ⟨trivial, inv.2.1, high⟩


theorem measure_dynamic_array (dyn : a.dynamic = true) (ih : MeasureLaw fmt a)
    (xs : List a.denote) :
    MeasuresBuffer (measureArray fmt a (measure fmt a)) (ArrayAt a xs) xs.length
      (fmt.header + fmt.sequence a xs) := by
  unfold measureArray
  simp only [dyn, ↓reduceIte]
  intro c post p n at_ P B lo use g pre oom stable rp rn dest eval cont
  refine advanceWords_does (B := B) _ oom stable dest (fun s m hp =>
    ⟨(eval s m hp).2.2.1, (eval s m hp).2.2.2.1⟩) fun start g₁ le₁ reads => ?_
  let T := B + 32 * fmt.header
  let init := Measured c pre T start
  have st : Stable g₁.nextVar init := Measured.stable (stable.mono le₁.vars) reads
  refine repeated_does n _ _ _ g₁ init xs.length (MeasuredPrefix fmt a xs T init)
    (fun _ _ _ _ h => by rw [h.1]; rfl) (fun s m hp => ?_) (fun g₂ _ next => ?_)
    (fun g₂ le next => ?_)
  · obtain ⟨_, len, _, _, held, _⟩ := eval s m hp.1
    have few := held.2.2.2.1
    refine ⟨len, by rw [← few]; exact BitVec.isLt _, ?_⟩
    simp only [MeasuredPrefix, Format.sequence, List.take_zero, List.map_nil, List.sum_nil,
      Nat.mul_zero, Nat.add_zero, List.map_cons, hp.2.2]
    exact ⟨trivial, hp, hp.2.1⟩
  · refine (Sat.forall (ι := Lowering) g fun g' =>
      measure_turn (c := c) (Q := post g') ih xs p P T lo g₁.nextVar g₂ init (oom g')
        (by rw [next]; exact Nat.lt_succ_self _) (rp.mono le₁.vars)
        (fun s m hp => ?_)).mono fun _ _ each g' _ => each g'
    obtain ⟨ptr, _, _, _, arr, clear⟩ := eval s m hp.1
    exact ⟨ptr, arr, clear⟩
  · let v := g₁.nextVar + 1
    refine (cont (.var v) g₂ (le₁.trans le) (Reads.var next)).mono fun _ _ d => d.weaken ?_
    rintro s m ⟨s₀, vals, rfl, inv⟩
    simp only [MeasuredPrefix, List.take_length] at inv
    obtain ⟨rfl, hp, high⟩ := inv
    let cur := BitVec.ofNat 256 (T + 32 * fmt.sequence a xs)
    rw [Nat.mul_add, ← Nat.add_assoc]
    refine ⟨(st s₀ m v cur (Nat.le_succ _) hp).1, high, ?_⟩
    change (s₀.vars.set v cur) v = cur
    simp [Ir.Vars.set]
end Omegyu.Compile.Codec
