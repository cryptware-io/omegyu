import Omegyu.Compile.Law.Codec.StringEval
import Omegyu.Compile.Law.Codec.Grow

/-!
# Byte copies and checks used by the ABI decoder

A calldata copy allocates a whole number of words. Its bytes are also
the representation used for an in-place memory string.

Mutation check. Starting the copy one byte later breaks `copy_does`.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

theorem padded_getD (b : ByteArray) (a j n : Nat) (lt : j < n) :
    (Ir.padded b a n).data.getD j 0 = dataByte b (a + j) := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, toList_padded]
  simp [lt, dataByte]

theorem size_padded (b : ByteArray) (a n : Nat) : (Ir.padded b a n).size = n := by
  simp only [Ir.padded, ByteArray.size, Array.size_ofFn]

/-- An access from at or above the end of the cells misses them. -/
theorem hit_above {cells : Option Ir.Cells} {offset size : Nat}
    (above : ∀ g, cells = some g → g.hi ≤ offset) : Ir.Cells.hit cells offset size = false := by
  cases cells with
  | none => rfl
  | some g =>
    have := above g rfl
    simp only [Ir.Cells.hit, decide_eq_false_iff_not]
    omega

/-- A check that reverts without data where its condition is not zero, in
front of the code `x` makes. -/
theorem check_sat {c : Ir.Context} {cond : Ir.Expr} {x : LowerM Ir.Code} {g : Lowering}
    {pre : Ir.Scope → Ir.Machine → Prop} {post : Lowering → Ir.Outcome → Prop}
    (bad : (∃ s m, pre s m ∧ cond.eval c s.vars ≠ 0) → ∀ g', post g' (.reverted .empty))
    (good : Sat x g fun code g' => Does c code (fun s m => pre s m ∧ cond.eval c s.vars = 0)
      (post g')) :
    Sat (do let code ← x; return .branch cond revertEmpty code) g
      fun code g' => Does c code pre (post g') :=
  Sat.bind (good.mono fun _ g' does => Sat.pure' (does_check (fun ex => bad ex g') does))

/-- Copying `n` bytes of the call data from `a` to memory just allocated:
the code panics with `Panic(0x41)` unless they end below `2 ^ 64`, and
otherwise goes on where the memory from the old heap, at least `lo`, holds
them and the heap is past them. -/
theorem copy_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop}
    (start size : Ir.Expr) (a n lo : Nat) (k : Ir.Expr → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop) (stable : Stable g.nextVar pre) (grows : GrowStable pre)
    (readsStart : Sim.Reads g.nextVar [start]) (readsSize : Sim.Reads g.nextVar [size])
    (eval : ∀ s m, pre s m → start.eval c s.vars = BitVec.ofNat 256 a ∧ a < 2 ^ 256 ∧
      size.eval c s.vars = BitVec.ofNat 256 n ∧ n % 32 = 0 ∧ n < 2 ^ 64 ∧ Heap c lo m)
    (oom : ∀ g', Sim.AllowsLimit (post g'))
    (cont : ∀ p g₁, g.Le g₁ → Sim.Reads g₁.nextVar [p] → Sat (k p) g₁ fun code g₂ =>
      Does c code (fun s m => pre s m ∧ ∃ heap, lo ≤ heap ∧
        p.eval c s.vars = BitVec.ofNat 256 heap ∧
        m.heap = heap + n ∧ ∀ j < n, m.memory (heap + j) = dataByte c.calldata (a + j))
        (post g₂)) :
    Sat (calldata.string start size k) g fun code g' => Does c code pre (post g') := by
  show Sat (allocate size fun p => do return .calldatacopy p start size (← k p)) g _
  unfold allocate
  refine named_does stable readsSize fun size' g₁ le₁ readsSize' => ?_
  have le : g.Le { g₁ with nextVar := g₁.nextVar + 1 } :=
    le₁.trans ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  refine Sat.bind (Sat.freshVar' (Sat.bind (Sat.bind
    ((cont (.var g₁.nextVar) _ le (Reads.var (Nat.lt_succ_self _))).mono
      fun y g₂ does => Sat.pure' (Sat.pure' ?_)))))
  intro s m ⟨h, sameSize⟩
  obtain ⟨hstart, small, hn, whole, nlt, heap⟩ := eval s m h
  have far : g.nextVar ≤ g₁.nextVar := le₁.vars
  have high := heap.high
  have setEval {e : Ir.Expr} {n' : Nat} (reads : Sim.Reads n' [e]) (le : n' ≤ g₁.nextVar) :
      e.eval c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap)) = e.eval c s.vars :=
    (Stable.eval (c := c) reads (e.eval c s.vars)) s m g₁.nextVar _ le rfl
  have pEval : (Ir.Expr.var g₁.nextVar).eval c (s.vars.set g₁.nextVar (BitVec.ofNat 256 m.heap)) =
      BitVec.ofNat 256 m.heap := by
    simp only [Ir.Expr.eval, Ir.Vars.set, ↓reduceIte]
  have nNat : (size'.eval c s.vars).toNat = n := by
    rw [sameSize, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have heapNat : (BitVec.ofNat 256 m.heap).toNat = m.heap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have round : (n + 31) / 32 * 32 = n := by omega
  have check := overruns_eval c _ (.var g₁.nextVar) size' m.heap n pEval
    (by rw [setEval readsSize' (Nat.le_refl _), sameSize, hn]) (by omega)
  simp only [Ir.Code.run, nNat, round, pEval, heapNat, setEval readsSize far,
    setEval readsStart far, hn, hstart]
  by_cases fits : m.heap + n < 2 ^ 64
  · simp only [check.mpr fits, ne_eq, not_true_eq_false, ↓reduceIte, hit_above heap.guarded,
      Bool.false_eq_true]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 256 by omega),
      Nat.mod_eq_of_lt small]
    refine does _ _ ⟨grows _ _ _ (stable s m _ _ far h) ⟨Nat.le_add_right _ _, fits,
      fun i lt => (Ir.Memory.write_apart _ (.inl lt)).symm, rfl⟩, m.heap, heap.low, pEval, rfl,
      fun j lt => ?_⟩
    simp only [Ir.Memory.write]
    rw [ite_eq_left (by rw [size_padded]; omega), Nat.add_sub_cancel_left, padded_getD _ _ _ _ lt]
  · simp only [ne_eq, mt check.mp fits, not_false_eq_true, ↓reduceIte]
    rw [setEval readsSize' (Nat.le_refl _), Ir.Bound.demand, nNat, heapNat]
    exact oom g₂ (.allocation m.heap n) (by simp only [Ir.Demand.Exceeds]; omega)

/-- A byte string copied whole from where data holds its encoding is a byte
string in memory. -/
theorem text_of_copy {M : Ir.Memory} {D : Nat → UInt8} {lo heap a stop : Nat} {v : List UInt8}
    (ok : TextOk D a stop v) (low : lo ≤ heap) (high : heap + (32 * chunks v.length + 32) < 2 ^ 64)
    (copied : ∀ j < 32 * chunks v.length + 32, M (heap + j) = D (a + j)) :
    Text M lo (heap + (32 * chunks v.length + 32)) heap v := by
  obtain ⟨words, _⟩ := ok
  simp only [chunks] at high copied ⊢
  rw [wordsFrom_succ] at words
  obtain ⟨first, rest⟩ := List.cons.inj words
  refine ⟨low, by omega, high, ?_, ?_⟩
  · rw [loadWord_wordOf, ← first]
    exact (wordOf_eq_iff _ _ _ _).mpr fun i lt => copied i (by omega)
  · rw [← rest]
    simp only [wordsAt, wordsFrom]
    apply List.map_congr_left
    intro i mem
    rw [List.mem_range] at mem
    rw [loadWord_wordOf]
    refine (wordOf_eq_iff _ _ _ _).mpr fun j lt => ?_
    have := copied (32 + 32 * i + j) (by omega)
    rw [show heap + 32 + 32 * i + j = heap + (32 + 32 * i + j) by omega, this]
    congr 1
    omega

theorem toNat_lit {n : Nat} (lt : n < 2 ^ 256) : (BitVec.ofNat 256 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

theorem Reads.ceil {n : Nat} {e : Ir.Expr} (reads : Sim.Reads n [e]) :
    Sim.Reads n [ceil32 e] := by
  unfold ceil32
  split
  · exact Reads.lit _
  · exact Reads.bin.mpr ⟨Reads.bin.mpr ⟨reads, Reads.lit _⟩,
      Reads.one.mpr fun v free => by simp [Ir.Expr.free, Compile.lit] at free⟩

theorem Reads.span {n : Nat} {e : Ir.Expr} (reads : Sim.Reads n [e]) : Sim.Reads n [span e] :=
  Reads.plus (Reads.ceil reads) 32

theorem word_lit (w : U256) : w = BitVec.ofNat 256 w.toNat :=
  BitVec.eq_of_toNat_eq (by rw [toNat_lit w.isLt])

/-- A condition of variables below `n` and nothing else of the machine. -/
theorem GrowStable.and {p : Ir.Scope → Ir.Machine → Prop} (grows : GrowStable p)
    (q : Ir.Scope → Prop) : GrowStable fun s m => p s m ∧ q s :=
  fun s m m' h grown => ⟨grows s m m' h.1 grown, h.2⟩

theorem Stable.var {n : Nat} {p : Ir.Scope → Ir.Machine → Prop} (stable : Stable n p)
    {c : Ir.Context} {e : Ir.Expr} (reads : Sim.Reads n [e]) (x : U256) :
    Stable n fun s m => p s m ∧ e.eval c s.vars = x :=
  Stable.and stable (Stable.eval reads x)

end Omegyu.Compile.Codec
