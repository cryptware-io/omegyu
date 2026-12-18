import Omegyu.Compile.Law.Codec.ArrayChecked
import Omegyu.Compile.Law.Codec.LayUnique

/-!
# A turn of the loop reading an array of dynamic values

After `i` turns, the array contains the leaves of the first `i` values.
These can point into the original input or above the array. The cursor
tracks the end of their tails. `itemTurn_does` proves the next turn
preserves this invariant. If decoding fails, `lay_unique` rules out
a different prefix that could make the array valid.

Mutations checked on the generated turn in isolation: stepping by
`a.size + 1` words breaks the store address in `itemTurn_does`. Continuing
with the base instead of the new cursor breaks the invariant.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- A property of each member of a list one longer. -/
theorem forall_snoc {α : Type} {xs : List α} {x : α} {R : Nat → α → Prop}
    (old : ∀ j (lt : j < xs.length), R j xs[j]) (new : R xs.length x) :
    ∀ j (lt : j < (xs ++ [x]).length), R j (xs ++ [x])[j] := by
  intro j lt
  by_cases before : j < xs.length
  · rw [List.getElem_append_left before]
    exact old j before
  · have last : j = xs.length := by simp at lt; omega
    subst last
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using new

/-- `Lay` of an array of dynamic values. -/
theorem lay_array_dynamic {W : Nat → U256} {stop limit b : Nat} {a : Ty}
    (dyn : a.dynamic = true) {xs : List a.denote} {h t : Nat} :
    Lay W stop limit b (.array a) xs h t ↔ W (b + h) = BitVec.ofNat 256 t ∧
      W (b + t) = BitVec.ofNat 256 xs.length ∧ (a.size = 0 → xs.length ≤ limit) ∧
      (∀ i (lt : i < xs.length), Lay W stop limit (b + t + 32) a xs[i] (32 * i)
        (32 * xs.length + 32 * tailsBefore a xs i)) ∧
      b + t + 32 + 32 * xs.length + 32 * tailsOf a xs ≤ stop := by
  simp only [Lay, dyn, ↓reduceIte]

/-- Values the data holds at the offsets of an array, each where the tails
before it end, are the first values of any other such array. -/
theorem prefix_unique {a : Ty} (small : a.small = true)
    {W : Nat → U256} {stop limit base N : Nat} (stopLt : stop < 2 ^ 64)
    (few : limit < 2 ^ 256) (xs ys : List a.denote)
    (le : xs.length ≤ ys.length)
    (layX : ∀ j (lt : j < xs.length),
      Lay W stop limit base a xs[j] (32 * j) (32 * N + 32 * tailsBefore a xs j))
    (layY : ∀ j (lt : j < ys.length),
      Lay W stop limit base a ys[j] (32 * j) (32 * N + 32 * tailsBefore a ys j)) :
    ys.take xs.length = xs := by
  have same : ∀ j (hx : j < xs.length) (hy : j < ys.length), xs[j] = ys[j] := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ih =>
      intro hx hy
      have takes : xs.take j = ys.take j := by
        apply List.ext_getElem (by simp; omega)
        intro k h₁ h₂
        simp only [List.getElem_take]
        simp only [List.length_take] at h₁
        exact ih k (by omega) (by omega) (by omega)
      have tails : tailsBefore a xs j = tailsBefore a ys j := by
        simp only [tailsBefore, takes]
      exact lay_unique a small W stop limit base (32 * j) (32 * N + 32 * tailsBefore a xs j) xs[j]
        ys[j] stopLt few (layX j hx) (by rw [tails]; exact layY j hy)
  apply List.ext_getElem (by simp; omega)
  intro k h₁ h₂
  simp only [List.getElem_take]
  exact (same k h₂ (by simp at h₁; omega)).symm

/-- After `i` turns of the loop reading the `N` values of an array of
dynamic values whose encoding starts at `A`, into words at `P`. -/
def Items {c : Ir.Context} (d : Payload c) (a : Ty) (A N P : Nat) (buf : Buffer)
    (base : Ir.Scope → Ir.Machine → Prop)
    (i : Nat) (vals : List U256) (s₀ : Ir.Scope) (m : Ir.Machine) : Prop :=
  ∃ xs : List a.denote, xs.length = i ∧
    vals = [BitVec.ofNat 256 (32 * N + 32 * tailsOf a xs)] ∧
    (∃ m₀, base s₀ m₀ ∧ m₀.heap = P ∧ Grown m₀ m) ∧
    m.memory.loadWord P = BitVec.ofNat 256 N ∧ P + (32 * (N * a.size) + 32) ≤ m.heap ∧
    A + 32 + 32 * N + 32 * tailsOf a xs ≤ d.stop ∧
    (∀ j (lt : j < xs.length),
      Payload.Lays d (A + 32) a xs[j] (32 * j) (32 * N + 32 * tailsBefore a xs j)) ∧
    ∀ j (lt : j < xs.length), Resident buf (P + (32 * (N * a.size) + 32)) m.memory m.heap a xs[j]
      (wordsAt m.memory (P + 32 + 32 * a.size * j) a.size)

/-- A turn of the loop reading an array of dynamic values: it reads the
value `i` at the head `32 * i` and the cursor, stores its leaves at its
words, and goes on with where its tail ends. -/
theorem itemTurn_does {c : Ir.Context} (d : Payload c) {Q : Ir.Outcome → Prop} (a : Ty)
    (dyn : a.dynamic = true) (small : a.small = true) (ih : ComponentLaw a)
    (inner p : Ir.Expr) (b h t A N P idx : Nat) (buf : Buffer)
    (base : Ir.Scope → Ir.Machine → Prop) (g₁ : Lowering) (lt : idx + 1 < g₁.nextVar)
    (vars : d.vars ≤ idx) (readsInner : Sim.Reads idx [inner]) (readsP : Sim.Reads idx [p])
    (eval : ∀ s m, base s m → Counted d a b h t N ∧ A = b + t ∧
      inner.eval c s.vars = BitVec.ofNat 256 (A + 32) ∧ p.eval c s.vars = BitVec.ofNat 256 P ∧
      (∀ cells, c.cells = some cells → cells.hi ≤ P) ∧ A + 32 + 32 * N ≤ d.stop ∧ buf.Safe c P ∧
      d.Ready buf (A + 32) s m)
    (bad : (∃ s m, base s m) → (¬ ∃ x, Payload.Lays d b (.array a) x h t) → Q (.reverted .empty))
    (oom : Sim.AllowsLimit Q) :
    Sat (component d.source a inner (.bin .add inner (times (.var idx) 32)) (.var (idx + 1))
        fun ws ended => do
          return storeAt (itemAt p (.var idx) a.size) ws (← pure (.continue_ [ended])))
      g₁ fun body _ => Does c body (Turn idx [idx + 1] N (Items d a A N P buf base) Q) Q := by
  have sizeLe := size_le_of_small a small
  have sizePos := Ty.size_pos a dyn
  let S := 32 * (N * a.size) + 32
  let preI (i cur : Nat) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
    (∃ m', Turn idx [idx + 1] N (Items d a A N P buf base) Q s m' ∧ Grown m' m) ∧
      s.vars idx = BitVec.ofNat 256 i ∧ s.vars (idx + 1) = BitVec.ofNat 256 cur ∧
      i < 2 ^ 64 ∧ cur < 2 ^ 64
  -- What a state of the turn holds.
  have facts (i cur : Nat) (s : Ir.Scope) (m : Ir.Machine) (hI : preI i cur s m) :
      ∃ s₀ m' m₀ xs, i < N ∧ xs.length = i ∧ cur = 32 * N + 32 * tailsOf a xs ∧
        base s₀ m₀ ∧ m₀.heap = P ∧ Grown m₀ m' ∧ Grown m' m ∧
        m'.memory.loadWord P = BitVec.ofNat 256 N ∧ P + S ≤ m'.heap ∧
        A + 32 + cur ≤ d.stop ∧
        (∀ j (lt : j < xs.length),
          Payload.Lays d (A + 32) a xs[j] (32 * j) (32 * N + 32 * tailsBefore a xs j)) ∧
        (∀ j (lt : j < xs.length), Resident buf (P + S) m'.memory m'.heap a xs[j]
          (wordsAt m'.memory (P + 32 + 32 * a.size * j) a.size)) ∧
        (∀ v < idx, s.vars v = s₀.vars v) ∧
        ∀ vals' m'', Items d a A N P buf base (i + 1) vals' s₀ m'' → Q (s.next vals' m'') := by
    obtain ⟨⟨m', ⟨s₀, i', vals, lt', inv, _, same, at_, valsAt, after⟩, grown⟩, hi, hcur, iLt,
      curLt⟩ := hI
    obtain ⟨xs, len, valsEq, ⟨m₀, hb, heap₀, grown₀⟩, load, top, ends, lays, leaves⟩ := inv
    have counted := (eval s₀ m₀ hb).1
    have nLt := counted.small
    have fits := counted.fits
    have ii : i' = i := by
      have := congrArg BitVec.toNat (at_.symm.trans hi)
      rwa [toNat_lit (by omega), toNat_lit (by omega)] at this
    subst ii
    have cc : cur = 32 * N + 32 * tailsOf a xs := by
      simp only [List.map_cons, List.map_nil] at valsAt
      rw [valsEq, hcur] at valsAt
      have := congrArg BitVec.toNat (List.cons.inj valsAt).1
      rwa [toNat_lit (by omega), toNat_lit (by omega)] at this
    exact ⟨s₀, m', m₀, xs, lt', len, cc, hb, heap₀, grown₀, grown, load, top, by omega, lays,
      leaves, same, after⟩
  have stableI (i cur : Nat) : Stable g₁.nextVar (preI i cur) :=
    fun s m v w le ⟨⟨m', turn, grown⟩, hi, hc, iLt, cLt⟩ =>
      ⟨⟨m', Turn.stable (by omega) (by simp; omega) s m' v w le turn, grown⟩,
        (Stable.eval (c := c) (Reads.var (show idx < g₁.nextVar by omega)) _) s m v w le hi,
        (Stable.eval (c := c) (Reads.var lt) _) s m v w le hc, iLt, cLt⟩
  have growsI (i cur : Nat) : GrowStable (preI i cur) :=
    fun s m m'' ⟨⟨m', turn, grown⟩, rest⟩ more => ⟨⟨m', turn, grown.trans more⟩, rest⟩
  have readsInner' : Sim.Reads g₁.nextVar [inner] := readsInner.mono (by omega)
  refine (Sat.forall (ι := Nat × Nat) (0, 0) fun ic => ih (c := c) (post := fun _ => Q) d inner
    (.bin .add inner (times (.var idx) 32)) (.var (idx + 1)) (A + 32) (32 * ic.1) ic.2 (P + S) buf
    _ g₁ (preI ic.1 ic.2) (by omega) small (stableI ic.1 ic.2) (growsI ic.1 ic.2) readsInner'
    (Reads.bin.mpr ⟨readsInner', Reads.times (Reads.var (by omega)) 32⟩) (Reads.var lt)
    (fun s m hI => ?_) (fun ex no _ => ?_) (fun _ => oom)
    (fun ws t' g₂ _ _ _ => ?_)).mono fun body _ each s m turn => ?_
  -- Where the value is.
  · obtain ⟨s₀, m', m₀, xs, iLt, len, cc, hb, heap₀, grown₀, grown, load, top, ends, _, _, same,
      _⟩ := facts ic.1 ic.2 s m hI
    obtain ⟨counted, _, hInner, _, cells, room, safe, ready⟩ := eval s₀ m₀ hb
    have nLt := counted.small
    have innerS : inner.eval c s.vars = BitVec.ofNat 256 (A + 32) := by
      rw [← hInner]
      exact Ir.Expr.eval_congr c inner fun v free =>
        same v (readsInner inner List.mem_cons_self v free)
    have headSize : a.headSize = 1 := by simp [Ty.headSize, dyn]
    refine ⟨counted.fits, ready.move safe (Nat.le_of_eq heap₀.symm)
      (grown₀.trans grown) (fun i l => same i (Nat.lt_of_lt_of_le l vars)),
      innerS, ?_, hI.2.2.1, by rw [headSize]; omega,
      by omega, ⟨by have := grown.le; omega, grown.high, fun cl found => ?_⟩,
        safe.later (Nat.le_add_right _ _)⟩
    · show inner.eval c s.vars + (times (.var idx) 32).eval c s.vars = _
      rw [innerS, times_eval c s.vars (.var idx) 32 ic.1 hI.2.1 (by decide) (by omega)
        (by omega), ← BitVec.ofNat_add, Nat.mul_comm ic.1 32]
    · have := cells cl found
      have := grown.le
      omega
  -- No value there, so no array.
  · obtain ⟨s, m, hI⟩ := ex
    obtain ⟨s₀, m', m₀, xs, iLt, len, cc, hb, _, _, _, _, _, _, lays, _, _, _⟩ :=
      facts ic.1 ic.2 s m hI
    obtain ⟨counted, hA, _⟩ := eval s₀ m₀ hb
    refine bad ⟨s₀, m₀, hb⟩ fun ⟨ys, lay⟩ => no ?_
    have ysLen := counted.length lay
    have parts := (lay_array_dynamic dyn).mp lay
    rw [← hA] at parts
    have pre := prefix_unique (N := N) small counted.fits (Payload.limit_lt counted.fits)
      xs ys (by omega) lays
      (fun j lt => by have := parts.2.2.2.1 j lt; rwa [ysLen] at this)
    have iys : ic.1 < ys.length := by omega
    refine ⟨ys[ic.1], ?_⟩
    have := parts.2.2.2.1 ic.1 iys
    have tails : tailsBefore a ys ic.1 = tailsOf a xs := by
      rw [← len, tailsBefore, pre]
      rfl
    rw [ysLen, tails, ← cc] at this
    exact this
  -- The value, stored.
  · refine Sat.bind (Sat.pure' (Sat.pure' fun s m ⟨hI, x, lay, rep, bound, tEval⟩ => ?_))
    obtain ⟨s₀, m', m₀, xs, iLt, len, cc, hb, heap₀, grown₀, grown, load, top, ends, lays,
      leaves, same, after⟩ := facts ic.1 ic.2 s m hI
    obtain ⟨counted, _, _, hP, cells, _, safe, _⟩ := eval s₀ m₀ hb
    have nLt := counted.small
    have high := grown.high
    have grownLe := grown.le
    have wsLen : ws.length = a.size := by
      have := Sim.Leaves.length a x _ rep.leaves
      simpa using this
    have pS : p.eval c s.vars = BitVec.ofNat 256 P := by
      rw [← hP]
      exact Ir.Expr.eval_congr c p fun v free => same v (readsP p List.mem_cons_self v free)
    have within : 32 * a.size * ic.1 + 32 * a.size ≤ 32 * a.size * N := by
      have := Nat.mul_le_mul_left (32 * a.size) iLt
      rwa [Nat.mul_succ] at this
    have e : 32 * a.size * N = 32 * (N * a.size) := by
      rw [Nat.mul_assoc, Nat.mul_comm a.size N]
    let B := P + 32 + 32 * a.size * ic.1
    have itemEval : (itemAt p (.var idx) a.size).eval c s.vars = BitVec.ofNat 256 B :=
      itemAt_eval c s.vars p (.var idx) a.size P ic.1 pS hI.2.1 (by omega) (by omega)
        (by omega)
    let W := ws.map (·.eval c s.vars)
    let M := storedAt m.memory B W
    have wLen : W.length = a.size := by simp [W, wsLen]
    have outside (k : Nat) (out : k < B ∨ B + 32 * a.size ≤ k) : M k = m.memory k :=
      storedAt_outside m.memory B W k (by rw [wLen]; exact out)
    rw [run_storeAt c s _ ws _ m B (fun cl found => by have := cells cl found; omega)
      (by rw [itemEval, toNat_lit (by omega)]) (by rw [wsLen]; omega)]
    simp only [Ir.Code.run, List.map_cons, List.map_nil]
    refine after _ _ ⟨xs ++ [x], by simp [len], ?_, ⟨m₀, hb, heap₀, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [tEval, tailsOf_append, cc]
      congr 2
      omega
    · exact (grown₀.trans grown).store fun k lt => outside k (by omega)
    · show M.loadWord P = _
      rw [loadWord_storedAt_outside _ _ _ _ (Or.inl (by omega))]
      exact (loadWord_agree fun k _ hk => grown.agree k (by omega)).symm.trans load
    · show P + S ≤ m.heap
      omega
    · rw [tailsOf_append]
      omega
    · refine forall_snoc (xs := xs) (x := x)
        (R := fun j v => Payload.Lays d (A + 32) a v (32 * j)
          (32 * N + 32 * tailsBefore a (xs ++ [x]) j)) (fun j lt => ?_) ?_
      · rw [tailsBefore_append a xs [x] j (Nat.le_of_lt lt)]
        exact lays j lt
      · rw [tailsBefore_append a xs [x] xs.length (Nat.le_refl _), tailsBefore_length, ← cc,
          len]
        exact lay
    · refine forall_snoc (xs := xs) (x := x)
        (R := fun j v => Resident buf (P + S) M m.heap a v
          (wordsAt M (P + 32 + 32 * a.size * j) a.size)) (fun j lt => ?_) ?_
      · have below : 32 * a.size * j + 32 * a.size ≤ 32 * a.size * ic.1 := by
          have := Nat.mul_le_mul_left (32 * a.size) (show j + 1 ≤ ic.1 by omega)
          rwa [Nat.mul_succ] at this
        show Resident buf (P + S) M m.heap a xs[j] (wordsAt M (P + 32 + 32 * a.size * j) a.size)
        rw [← wordsAt_agree (M := m'.memory) fun k lo hk => (grown.agree k (by omega)).trans
          (outside k (by omega)).symm]
        have inputEnd := safe.end_
        exact Resident.grow (leaves j lt) (fun k hk => (grown.agree k hk.2.1).trans
          (outside k (by have := hk.2.2; omega)).symm) grownLe high
      · show Resident buf (P + S) M m.heap a x (wordsAt M (P + 32 + 32 * a.size * xs.length) a.size)
        have words : wordsAt M B a.size = W := by
          have := wordsAt_storedAt m.memory B W 0 a.size (by omega)
          simpa [← wLen] using this
        rw [len, words]
        have inputEnd := safe.end_
        exact Resident.grow rep (fun k hk => (outside k (by have := hk.2.2; omega)).symm)
          (Nat.le_refl _) high
  -- Every state of the turn is one of these.
  · obtain ⟨s₀, i, vals, iLt, inv, shape, same, at_, valsAt, after⟩ := turn
    obtain ⟨xs, len, valsEq, ⟨m₀, hb, heap₀, grown₀⟩, load, top, ends, lays, leaves⟩ := inv
    have counted := (eval s₀ m₀ hb).1
    have nLt := counted.small
    have fits := counted.fits
    refine each (i, 32 * N + 32 * tailsOf a xs) s m ⟨⟨m, ⟨s₀, i, vals, iLt,
      ⟨xs, len, valsEq, ⟨m₀, hb, heap₀, grown₀⟩, load, top, ends, lays, leaves⟩, shape, same,
      at_, valsAt, after⟩, Grown.refl grown₀.high⟩, at_, ?_, by omega, by omega⟩
    simp only [List.map_cons, List.map_nil] at valsAt
    rw [valsEq] at valsAt
    exact (List.cons.inj valsAt).1

end Omegyu.Compile.Codec
