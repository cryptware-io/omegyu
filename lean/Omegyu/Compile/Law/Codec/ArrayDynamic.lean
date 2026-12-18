import Omegyu.Compile.Law.Codec.ArrayStatic
import Omegyu.Compile.Law.Codec.ArrayItems

/-!
# Arrays of dynamically encoded values

The array starts with a count and one head per element. Check that these
fit before allocating. The loop carries a cursor into the tails and writes
the representation of each decoded value above the count in memory.

Mutations checked on the generated code in isolation: starting the loop
with a zero cursor instead of the heads' size and storing zero instead of
the count both break the initial invariant of `arrayDynamic_does`.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

theorem arrayDynamic_does {c : Ir.Context} (d : Payload c) {post : Lowering → Ir.Outcome → Prop} (a : Ty)
    (dyn : a.dynamic = true) (ih : ComponentLaw a) (small : a.small = true)
    (start count tail : Ir.Expr)
    (b h t N fence : Nat) (buf : Buffer) (use : List Ir.Expr → Ir.Expr → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop) (vars : d.vars ≤ g.nextVar)
    (stable : Stable g.nextVar pre)
    (grows : GrowStable pre) (readsStart : Sim.Reads g.nextVar [start])
    (readsCount : Sim.Reads g.nextVar [count]) (readsTail : Sim.Reads g.nextVar [tail])
    (eval : ∀ s m, pre s m → Counted d a b h t N ∧
      start.eval c s.vars = BitVec.ofNat 256 (b + t) ∧
      count.eval c s.vars = BitVec.ofNat 256 N ∧
      tail.eval c s.vars = BitVec.ofNat 256 t ∧ Heap c fence m ∧ buf.Safe c fence ∧
      d.Ready buf b s m)
    (bad : (∃ s m, pre s m) → (¬ ∃ x, Payload.Lays d b (.array a) x h t) →
      ∀ g', post g' (.reverted .empty))
    (oom : ∀ g', Sim.AllowsLimit (post g'))
    (cont : ∀ ws t' g₁, g.Le g₁ → Sim.Reads g₁.nextVar ws → Sim.Reads g₁.nextVar [t'] →
      Sat (use ws t') g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
        ∃ x, Payload.Lays d b (.array a) x h t ∧ Decoded buf c s.vars m fence (.array a) x ws ∧
          b + t + 32 * tailWords (.array a) x ≤ d.stop ∧
          t'.eval c s.vars = BitVec.ofNat 256 (t + 32 * tailWords (.array a) x)) (post g₂)) :
    Sat (named (plus start 32) fun inner => do
      let filled ← allocate (plus (times count (32 * a.size)) 32) fun p => do
        let read ← repeated count [times count 32]
          (fun i state continue_ => do
            let cursor ← oneWord "a cursor" state
            component d.source a inner (.bin .add inner (times i 32)) cursor fun ws ended => do
              return storeAt (itemAt p i a.size) ws (← continue_ [ended]))
          fun state => do
            let ended ← oneWord "a cursor" state
            named (.bin .add (plus tail 32) ended) fun tail => use [p] tail
        return .mstore p count read
      return .branch (.bin .gt (.bin .add inner (times count 32)) d.source.stop)
        revertEmpty filled)
      g fun code g' => Does c code pre (post g') := by
  let A := b + t
  let S := 32 * (N * a.size) + 32
  let Z := d.stop
  have sizeLe := size_le_of_small a small
  have n32 {s m} (hp : pre s m) :
      (times count 32).eval c s.vars = BitVec.ofNat 256 (32 * N) := by
    have := (eval s m hp).1.small
    rw [times_eval c s.vars count 32 N (eval s m hp).2.2.1 (by decide) (by omega)
      (by omega), Nat.mul_comm]
  refine named_does stable (Reads.plus readsStart 32) fun inner g₁ le₁ readsInner => ?_
  let pre₁ (s : Ir.Scope) m := pre s m ∧ inner.eval c s.vars = BitVec.ofNat 256 (A + 32)
  refine (?_ : Sat _ g₁ fun code g' => Does c code pre₁ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨hp, same⟩ => ⟨hp, by
      rw [same, eval_plus, (eval s m hp).2.1, ← BitVec.ofNat_add]⟩
  have check {s m} (hp : pre₁ s m) :
      (Ir.Expr.bin .gt (.bin .add inner (times count 32)) d.source.stop).eval c s.vars = 0
      ↔ A + 32 + 32 * N ≤ Z := by
    have counted := (eval s m hp.1).1
    have := counted.small
    have room := counted.room
    have fits := counted.fits
    rw [gt_eval]
    change (inner.eval c s.vars + (times count 32).eval c s.vars).toNat ≤ _ ↔ _
    rw [hp.2, n32 hp.1, ← BitVec.ofNat_add, (eval s m hp.1).2.2.2.2.2.2.stopEval, toNat_lit (by omega),
      toNat_lit (by omega)]
  refine check_sat ?_ ?_
  · intro ⟨s, m, hp, nz⟩
    refine bad ⟨s, m, hp.1⟩ (fun ⟨xs, lay⟩ => nz ((check hp).mpr ?_))
    have ends := ((lay_array_dynamic dyn).mp lay).2.2.2.2
    rw [(eval s m hp.1).1.length lay] at ends
    omega
  let pre₂ s m := pre₁ s m ∧ A + 32 + 32 * N ≤ Z
  refine (?_ : Sat _ g₁ fun code g' => Does c code pre₂ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨hp, z⟩ => ⟨hp, (check hp).mp z⟩
  have stable₁ : Stable g₁.nextVar pre₁ := Stable.var (stable.mono le₁.vars) readsInner _
  have stable₂ : Stable g₁.nextVar pre₂ := Stable.and stable₁ (Stable.const _)
  refine allocate_does _ S (max fence (cellsTop c)) _ g₁ pre₂ stable₂
    (Reads.plus (Reads.times (readsCount.mono le₁.vars) _) 32) (fun s m hp => ?_)
    (fun _ _ _ exceeds g => oom g _ exceeds) fun p g₂ le₂ readsP => ?_
  · obtain ⟨counted, _, hc, _, heap⟩ := eval s m hp.1.1
    have nLt := counted.small
    have prod := Nat.mul_le_mul_left N sizeLe
    exact ⟨span_count_eval c s.vars count a.size N hc nLt sizeLe, by omega, by omega, Heap.top heap.1⟩
  let base (P : Nat) (s : Ir.Scope) m :=
    pre₂ s m ∧ max fence (cellsTop c) ≤ P ∧ p.eval c s.vars = BitVec.ofNat 256 P
  let inv (P : Nat) := Items d a A N P buf (base P)
  let init (P : Nat) (s : Ir.Scope) m := count.eval c s.vars = BitVec.ofNat 256 N ∧
    N < 2 ^ 256 ∧ inv P 0 [(times count 32).eval c s.vars] s m
  refine Sat.bind ((Sat.forall (ι := Nat) 0 fun P =>
    repeated_does (c := c) (post := post) count [times count 32] _ _ g₂ (init P) N (inv P)
      (fun _ _ _ _ h => by obtain ⟨_, _, rfl, _⟩ := h; rfl)
      (fun _ _ h => h) (fun g₃ le₃ next => ?_) (fun g₃ le₃ next => ?_)).mono
        fun read g' each => Sat.pure' ?_)
  · refine (Sat.forall (ι := Lowering) g₂ fun g' =>
      itemTurn_does (c := c) (Q := post g') d a dyn small ih inner p b h t A N P g₂.nextVar buf
        (base P) g₃ (by rw [next]; exact Nat.lt_succ_self _)
        (Nat.le_trans vars (le₁.trans le₂).vars) (readsInner.mono le₂.vars) readsP
        (fun s m hp => ⟨(eval s m hp.1.1.1).1, rfl, hp.1.1.2, hp.2.2,
          cells_le_top hp.2.1, hp.1.2, (eval s m hp.1.1.1).2.2.2.2.2.1.later
            (Nat.le_trans (Nat.le_max_left _ _) hp.2.1),
          (eval s m hp.1.1.1).2.2.2.2.2.2.later (by unfold A; omega)⟩)
        (fun ⟨s, m, hp⟩ no => bad ⟨s, m, hp.1.1.1⟩ no g') (oom g')).mono
      fun body _ each g' _ => each g'
  · let endVar := g₂.nextVar + 1
    let final := Ir.Expr.bin .add (plus tail 32) (.var endVar)
    have le := le₁.trans (le₂.trans le₃)
    have rp := readsP.mono le₃.vars
    have rf : Reads g₃.nextVar [final] :=
      Reads.bin.mpr ⟨Reads.plus (readsTail.mono le.vars) _, Reads.var next⟩
    let done (s : Ir.Scope) m := pre s m ∧
      ∃ x, Payload.Lays d b (.array a) x h t ∧ Decoded buf c s.vars m fence (.array a) x [p] ∧
        A + 32 * tailWords (.array a) x ≤ Z ∧
        final.eval c s.vars = BitVec.ofNat 256 (t + 32 * tailWords (.array a) x)
    have stableDone : Stable g₃.nextVar done := by
      rintro s m v w hv ⟨hp, x, lay, rep, ends, eq⟩
      refine ⟨stable.mono le.vars s m v w hv hp, x, lay, ?_, ends,
        Stable.eval rf _ s m v w hv eq⟩
      unfold Decoded
      rw [rp.eval_set c s.vars hv w]
      exact rep
    refine (named_does (c := c) (post := post) (use := fun t' => use [p] t')
      stableDone rf fun t' g₄ le₄ rt => (cont [p] t' g₄ (le.trans le₄)
        (rp.mono le₄.vars) rt).mono fun k _ does => does.weaken
          fun _ _ ⟨⟨hp, x, lay, rep, ends, eq⟩, same⟩ =>
            ⟨hp, x, lay, rep, ends, same.trans eq⟩).mono fun k _ does => does.weaken ?_
    rintro s m ⟨s₀, vals, rfl, xs, len, rfl, ⟨m₀, ⟨hp, low, ptr⟩, heap, grown⟩,
      load, top, ends, lays, leaves⟩
    have counted := (eval s₀ m₀ hp.1.1).1
    have ht := (eval s₀ m₀ hp.1.1).2.2.2.1
    have high := grown.high
    let cur := BitVec.ofNat 256 (32 * N + 32 * tailsOf a xs)
    have fresh : g₂.nextVar ≤ endVar := Nat.le_succ _
    have before := Nat.le_trans (le₁.trans le₂).vars fresh
    have lay : Payload.Lays d b (.array a) xs h t := by
      refine (lay_array_dynamic dyn).mpr ⟨counted.first, by rw [len]; exact counted.count,
        fun zero => by have := Ty.size_pos a dyn; omega, ?_, ?_⟩
      · rw [← len] at lays; exact lays
      · rw [len]; exact ends
    have words : tailWords (.array a) xs = 1 + (N + tailsOf a xs) := by
      rw [tailWords_array, dyn, len]; rfl
    refine ⟨stable s₀ m endVar cur before (grows _ _ _ hp.1.1 grown), xs, lay,
      ?_, ?_, ?_⟩
    · have addr := Stable.evals (c := c) readsP [BitVec.ofNat 256 P] s₀ m endVar cur fresh
        (by simp [ptr])
      have fl := Nat.le_trans (Nat.le_max_left _ _) low
      have safe := (eval s₀ m₀ hp.1.1).2.2.2.2.2.1
      have size : P + 32 + 32 * a.size * xs.length = P + (32 * (N * a.size) + 32) := by
        rw [len, Nat.mul_assoc, Nat.mul_comm a.size N]
        omega
      change Resident buf fence m.memory m.heap (.array a) xs
        ([p].map (·.eval c (s₀.vars.set endVar cur)))
      change [p].map (·.eval c (s₀.vars.set endVar cur)) = _ at addr
      rw [addr]
      refine Resident.array (Nat.le_trans safe.low fl) fl (by rw [size]; exact top) high
        (by have := counted.small; rw [len, load, toNat_lit (by omega)]) ?_
      rw [size]
      exact leaves
    · rw [words]; omega
    · have tailEq := Stable.eval (c := c) readsTail _ s₀ m endVar cur before ht
      change (plus tail 32).eval c (s₀.vars.set endVar cur) +
        (s₀.vars.set endVar cur) endVar = _
      change tail.eval c (s₀.vars.set endVar cur) = _ at tailEq
      rw [eval_plus, tailEq, show (s₀.vars.set endVar cur) endVar = cur by simp [Ir.Vars.set],
        words]
      unfold cur
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1
      omega
  · rintro s m ⟨m₀, hp, heap, grown, _, ptr, top⟩
    have low := heap.low
    have high := heap.high
    have counted := (eval s m₀ hp.1.1).1
    have nLt := counted.small
    have hc := (eval s m₀ hp.1.1).2.2.1
    simp only [Ir.Code.run, ptr, toNat_lit (show m₀.heap < 2 ^ 256 by omega),
      hit_above heap.guarded, Bool.false_eq_true, ↓reduceIte, hc]
    refine each m₀.heap _ _ ⟨hc, by omega, [], rfl, ?_,
      ⟨m₀, ⟨hp, low, ptr⟩, rfl, grown.store ?_⟩, loadWord_storeWord_self _ _ _,
      Nat.le_of_eq top.symm, ?_, by simp, by simp⟩
    · simp [n32 hp.1.1, tailsOf]
    · intro i hi
      exact storedAt_outside _ _ [BitVec.ofNat 256 N] i (.inl hi)
    · simpa [tailsOf] using hp.2

end Omegyu.Compile.Codec
