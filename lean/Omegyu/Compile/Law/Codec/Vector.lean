import Omegyu.Compile.Law.Codec.Nested

/-!
# Fixed arrays of dynamic values

`each_does`: the code `each` makes from a component's code reads values of
one type in turn as members of a tuple, each by `ComponentLaw`, the first
found the only one there (`lay_unique`).  `componentLaw_vector`:
`ComponentLaw` of a fixed array, a tuple of its values from where its
offset points when they are dynamic, its words when they are static.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- Values of `a` in the payload as components of a tuple at `b` in turn,
the first's head at `b + 32 * k` and its tail at `b + t`. -/
def LayEachFrom {c : Ir.Context} (d : Payload c) (b : Nat) (a : Ty) (xs : List a.denote) (k t : Nat) :
    Prop :=
  ∀ i (lt : i < xs.length), Payload.Lays d b a xs[i] (32 * (k + i)) (t + 32 * tailsBefore a xs i)

/-- The leaves of values of `a` in turn, `a.size` words each. -/
def LeavesEach (M : Ir.Memory) (lo heap : Nat) (a : Ty) (xs : List a.denote)
    (ws : List U256) : Prop :=
  ws.length = xs.length * a.size ∧
    ∀ i (lt : i < xs.length), Leaves M lo heap a xs[i] ((ws.drop (i * a.size)).take a.size)

/-- The first value laid out, then the others from where its tail ends. -/
theorem layEachFrom_cons {c : Ir.Context} {d : Payload c} {b : Nat} {a : Ty} {x : a.denote}
    {xs : List a.denote} {k t : Nat} :
    LayEachFrom d b a (x :: xs) k t ↔
      Payload.Lays d b a x (32 * k) t ∧ LayEachFrom d b a xs (k + 1) (t + 32 * tailWords a x) := by
  constructor
  · intro lay
    refine ⟨?_, fun i lt => ?_⟩
    · have := lay 0 (by simp)
      simp only [List.getElem_cons_zero, tailsBefore_zero, Nat.add_zero, Nat.mul_zero] at this
      exact this
    have := lay (i + 1) (by simp; omega)
    simp only [List.getElem_cons_succ, tailsBefore_cons] at this
    rw [show 32 * (k + 1 + i) = 32 * (k + (i + 1)) by omega,
      show t + 32 * tailWords a x + 32 * tailsBefore a xs i =
        t + 32 * (tailWords a x + tailsBefore a xs i) by omega]
    exact this
  · rintro ⟨first, rest⟩ i lt
    cases i with
    | zero => simpa [tailsBefore_zero] using first
    | succ i =>
      have := rest i (by simp at lt; omega)
      simp only [List.getElem_cons_succ, tailsBefore_cons]
      rw [show 32 * (k + (i + 1)) = 32 * (k + 1 + i) by omega,
        show t + 32 * (tailWords a x + tailsBefore a xs i) =
          t + 32 * tailWords a x + 32 * tailsBefore a xs i by omega]
      exact this

/-- The leaves of a first value, then of the others. -/
theorem leavesEach_cons {M : Ir.Memory} {lo heap : Nat} {a : Ty} {x : a.denote}
    {xs : List a.denote} {ws ws' : List U256} (len : ws.length = a.size)
    (first : Leaves M lo heap a x ws) (rest : LeavesEach M lo heap a xs ws') :
    LeavesEach M lo heap a (x :: xs) (ws ++ ws') := by
  refine ⟨by simp [len, rest.1, Nat.succ_mul]; omega, fun i lt => ?_⟩
  cases i with
  | zero => simpa [List.take_left' len] using first
  | succ i =>
    have := rest.2 i (by simp at lt; omega)
    rw [List.getElem_cons_succ, Nat.succ_mul, Nat.add_comm (i * a.size) a.size,
      ← List.drop_drop, List.drop_left' len]
    exact this

/-- Values of `a`, dynamic, read in turn by their component's code. -/
theorem each_does {c : Ir.Context} (d : Payload c) {post : Lowering → Ir.Outcome → Prop} (a : Ty)
    (ih : ComponentLaw a) (small : a.small = true)
    (dyn : a.dynamic = true) (inner : Ir.Expr) (B fence : Nat) (buf : Buffer) :
    (n k t : Nat) → (tail : Ir.Expr) → (use : List Ir.Expr → Ir.Expr → LowerM Ir.Code) →
    (g : Lowering) → (pre : Ir.Scope → Ir.Machine → Prop) →
    d.vars ≤ g.nextVar → Sim.Reads g.nextVar [inner] → Stable g.nextVar pre → GrowStable pre →
    Sim.Reads g.nextVar [tail] →
    (∀ s m, pre s m → d.stop < 2 ^ 64 ∧ d.Ready buf B s m ∧
      inner.eval c s.vars = BitVec.ofNat 256 B ∧ tail.eval c s.vars = BitVec.ofNat 256 t ∧
      B + 32 * (k + n) ≤ d.stop ∧ B + t ≤ d.stop ∧ Heap c fence m ∧ buf.Safe c fence) →
    ((∃ s m, pre s m) → (¬ ∃ xs : List a.denote, xs.length = n ∧ LayEachFrom d B a xs k t) →
      ∀ g', post g' (.reverted .empty)) →
    (∀ g', Sim.AllowsLimit (post g')) →
    (∀ ws t' g₁, g.Le g₁ → Sim.Reads g₁.nextVar ws → Sim.Reads g₁.nextVar [t'] →
      Sat (use ws t') g₁ fun code g₂ => Does c code (fun s m => pre s m ∧
        ∃ xs : List a.denote, xs.length = n ∧ LayEachFrom d B a xs k t ∧
          (∀ M, (∀ i, buf.Keeps fence m.heap i → m.memory i = M i) →
            LeavesEach M buf.lo m.heap a xs (ws.map (·.eval c s.vars))) ∧
          B + t + 32 * tailsOf a xs ≤ d.stop ∧
          t'.eval c s.vars = BitVec.ofNat 256 (t + 32 * tailsOf a xs)) (post g₂)) →
    Sat (each (fun k => component d.source a inner (plus inner (32 * k))) k n tail use) g
      fun code g' => Does c code pre (post g')
  | 0, k, t, tail, use, g, pre, _, _, _, _, readsTail, eval, _, _, cont => by
    simp only [each]
    refine (cont [] tail g (.refl g) (fun _ mem => by cases mem) readsTail).mono fun _ _ does =>
      does.weaken fun s m hp => ?_
    obtain ⟨_, _, _, at_, _, ends, _⟩ := eval s m hp
    refine ⟨hp, [], rfl, fun _ lt => absurd lt (Nat.not_lt_zero _),
      fun _ _ => ⟨by simp, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩, ?_, ?_⟩
    · simp only [tailsOf, List.map_nil, List.sum_nil]; omega
    · simp only [tailsOf, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero]; exact at_
  | n + 1, k, t, tail, use, g, pre, vars, readsInner, stable, grows, readsTail, eval, bad, oom,
      cont => by
    simp only [each]
    have heads : a.headSize = 1 := by simp [Ty.headSize, dyn]
    refine ih d inner (plus inner (32 * k)) tail B (32 * k) t fence buf _ g pre vars small stable grows
      readsInner (Reads.plus readsInner _) readsTail (fun s m hp => ?_)
      (fun ex no => bad ex fun ⟨xs, len, lay⟩ => ?_) oom ?_
    · obtain ⟨size, ready, atI, atT, within, ends, heap⟩ := eval s m hp
      exact ⟨size, ready, atI, by rw [eval_plus, atI, ← BitVec.ofNat_add], atT,
        by rw [heads]; omega, ends, heap⟩
    · cases xs with
      | nil => cases len
      | cons x xs => exact no ⟨x, (layEachFrom_cons.mp lay).1⟩
    intro ws t' g₁ le₁ readsWs readsT
    by_cases found : ∃ x, Payload.Lays d B a x (32 * k) t
    case neg =>
      refine (each_does d a ih small dyn inner B fence buf n (k + 1) 0 t' _ g₁ (fun _ _ => False)
        (Nat.le_trans vars le₁.vars) (readsInner.mono le₁.vars)
        (fun _ _ _ _ _ no => no) (fun _ _ _ no _ => no) readsT
        (fun _ _ no => no.elim) (fun ⟨_, _, no⟩ => no.elim) oom ?_).mono fun k g₂ does =>
          does.weaken fun _ _ ⟨_, x, lay, _⟩ => found ⟨x, lay⟩
      intro ws' t'' g₂ le₂ readsWs' readsT''
      exact (cont (ws ++ ws') t'' g₂ (le₁.trans le₂)
        (Reads.append (readsWs.mono le₂.vars) readsWs') readsT'').mono fun k g₃ does =>
          does.weaken fun _ _ no => no.1.elim
    obtain ⟨x₀, lay₀⟩ := found
    let t₁ := t + 32 * tailWords a x₀
    have same (s : Ir.Scope) (m : Ir.Machine) (hp : pre s m) (x : a.denote)
        (lay : Payload.Lays d B a x (32 * k) t) : x = x₀ :=
      lay_unique a small _ _ _ _ _ _ x x₀ (eval s m hp).1
        (Payload.limit_lt (eval s m hp).1) lay lay₀
    let pre' (s : Ir.Scope) (m : Ir.Machine) : Prop := pre s m ∧ Decoded buf c s.vars m fence a x₀ ws ∧
      B + t₁ ≤ d.stop ∧ t'.eval c s.vars = BitVec.ofNat 256 t₁
    refine (each_does d a ih small dyn inner B fence buf n (k + 1) t₁ t' _ g₁ pre'
      (Nat.le_trans vars le₁.vars) (readsInner.mono le₁.vars)
      (fun s m v w le ⟨hp, rep, ends, at_⟩ => ⟨stable.mono le₁.vars s m v w le hp,
        Decoded.set readsWs le w rep, ends, (Stable.eval readsT _) s m v w le at_⟩)
      (fun s m m' ⟨hp, rep, ends, at_⟩ grown =>
        ⟨grows s m m' hp grown, Resident.grow rep (fun i h => grown.agree i h.2.1)
          grown.le grown.high, ends, at_⟩)
      readsT (fun s m ⟨hp, _, ends, at_⟩ => ?_)
      (fun ⟨s, m, hp, _⟩ no => bad ⟨s, m, hp⟩ fun ⟨xs, len, lay⟩ => ?_) oom ?_).mono
        fun k g₂ does => does.weaken fun s m ⟨hp, x, lay, rep, ends, at_⟩ => ?_
    · obtain ⟨size, ready, atI, _, within, _, heap⟩ := eval s m hp
      exact ⟨size, ready, atI, at_, by omega, ends, heap⟩
    · cases xs with
      | nil => cases len
      | cons x xs =>
        obtain ⟨first, rest⟩ := layEachFrom_cons.mp lay
        rw [same s m hp x first] at rest
        exact no ⟨xs, by simpa using len, rest⟩
    · intro ws' t'' g₂ le₂ readsWs' readsT''
      refine (cont (ws ++ ws') t'' g₂ (le₁.trans le₂)
        (Reads.append (readsWs.mono le₂.vars) readsWs') readsT'').mono fun k g₃ does =>
          does.weaken fun s m ⟨⟨hp, rep, _, _⟩, xs, len, lay, leaves, ends, at_⟩ => ?_
      have lenW : (ws.map (·.eval c s.vars)).length = a.size := leaves_length a small x₀ _ rep.leaves
      refine ⟨hp, x₀ :: xs, by simp [len], layEachFrom_cons.mpr ⟨lay₀, lay⟩, ?_, ?_, ?_⟩
      · rw [List.map_append]
        exact fun M h => leavesEach_cons lenW (rep M h) (leaves M h)
      · rw [tailsOf_cons]; omega
      · rw [at_, tailsOf_cons]; congr 1; omega
    · rw [same s m hp x lay] at rep ends at_
      exact ⟨hp, rep, by simp only [t₁]; omega, by simp only [t₁]; exact at_⟩

/-- A fixed array of dynamic values takes an offset for each and their
tails in the tail. -/
theorem tailWords_vector {a : Ty} {n : Nat} {p : 0 < n} (dyn : a.dynamic = true)
    (xs : (Ty.vector a n p).denote) : tailWords (.vector a n p) xs = n + tailsOf a xs.1 := by
  obtain ⟨xs, len⟩ := xs
  have each : (xs.map a.abi).map List.length = xs.map (tailWords a) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => by simp [tailWords, dyn]
  simp only [tailWords, Ty.dynamic, dyn, ↓reduceIte, Ty.abi, Abi.sequence, List.length_append,
    length_offsets, List.length_map, len, List.length_flatten, each, tailsOf]

/-- A fixed array: of dynamic values, the tuple of its values from where its
offset points; of static values, its words. -/
theorem componentLaw_vector (a : Ty) (n : Nat) (p : 0 < n) (ih : ComponentLaw a) :
    ComponentLaw (.vector a n p) := by
  cases dyn : a.dynamic
  case false => exact componentLaw_static _ (by simp [Ty.dynamic, dyn])
  intro c post d base head tail b h t fence buf use g pre vars small stable grows readsBase readsHead readsTail
    eval bad oom cont
  simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
  have heads : n ≤ n * a.size := by
    have := Ty.headSize_le_size a
    simp only [Ty.headSize, dyn, ↓reduceIte] at this
    exact Nat.le_mul_of_pos_right n this
  have code : component d.source (.vector a n p) base head tail use = nested d.source n base head
      tail (fun inner => each (fun k => component d.source a inner (plus inner (32 * k))) 0 n
        (lit (32 * n))) use := by
    simp only [component, dyn, ↓reduceIte]
  rw [code]
  have lay (x : (Ty.vector a n p).denote) : Payload.Lays d b (.vector a n p) x h t ↔
      d.word (b + h) = BitVec.ofNat 256 t ∧ LayEachFrom d (b + t) a x.1 0 (32 * n) ∧
        b + t + 32 * n + 32 * tailsOf a x.1 ≤ d.stop := by
    simp only [Payload.Lays, Lay, dyn, ↓reduceIte, LayEachFrom, Nat.zero_add]
  refine nested_does d n base head tail b h t fence buf _ use g pre vars stable
    readsBase readsTail readsHead (by omega)
    (fun s m hp => ?_) (fun ex no => bad ex fun ⟨x, found⟩ => no ?_) ?_
  · obtain ⟨size, ready, atB, atH, atT, within, ends, _, safe⟩ := eval s m hp
    simp only [Ty.headSize, Ty.dynamic, dyn, ↓reduceIte] at within
    exact ⟨size, ready, atB, atH, atT, by omega, ends, safe⟩
  · obtain ⟨first, _, ends⟩ := (lay x).mp found
    exact ⟨first, by omega⟩
  intro inner g₁ le₁ readsInner
  let pre₂ (s : Ir.Scope) (m : Ir.Machine) : Prop :=
    pre s m ∧ d.word (b + h) = BitVec.ofNat 256 t ∧
      inner.eval c s.vars = BitVec.ofNat 256 (b + t) ∧ b + t + 32 * n ≤ d.stop
  have stable₂ : Stable g₁.nextVar pre₂ := fun s m v w le ⟨hp, first, atI, within⟩ =>
    ⟨stable.mono le₁.vars s m v w le hp, first, (Stable.eval readsInner _) s m v w le atI,
      within⟩
  refine each_does d a ih small.2 dyn inner (b + t) fence buf n 0 (32 * n) (lit (32 * n)) _ g₁
    pre₂ (Nat.le_trans vars le₁.vars) readsInner stable₂
    (fun s m m' ⟨hp, rest⟩ grown => ⟨grows s m m' hp grown, rest⟩)
    (Reads.lit _) (fun s m hp => ?_)
    (fun ⟨s, m, hp⟩ no => bad ⟨s, m, hp.1⟩ fun ⟨x, found⟩ => no ⟨x.1, x.2, ((lay x).mp found).2.1⟩)
    oom ?_
  · obtain ⟨size, ready, _, _, _, _, _, heap⟩ := eval s m hp.1
    exact ⟨size, ready.later (by omega), hp.2.2.1, rfl, by omega, by omega, heap⟩
  intro ws ended g₂ le₂ readsWs readsEnded
  refine named_does (Stable.and (stable₂.mono le₂.vars) fun s m v w le ⟨xs, len, all, leaves,
    ends, atE⟩ => ⟨xs, len, all, by rw [readsWs.eval_set c s.vars le w]; exact leaves, ends,
      (Stable.eval readsEnded _) s m v w le atE⟩)
    (Reads.sum (readsTail.mono (le₁.trans le₂).vars) readsEnded) ?_
  intro tail' g₃ le₃ readsT'
  refine (cont ws tail' g₃ (le₁.trans (le₂.trans le₃)) (readsWs.mono le₃.vars) readsT').mono
    fun k g₄ does => does.weaken
      fun s m ⟨⟨⟨hp, first, _, _⟩, xs, len, all, leaves, ends, atE⟩, atT'⟩ =>
        ⟨hp, ⟨xs, len⟩, (lay ⟨xs, len⟩).mpr ⟨first, all, by omega⟩, ?_, ?_, ?_⟩
  · intro M agree
    specialize leaves M agree
    refine ⟨by rw [leaves.1, len], fun i lt => leaves.2 i lt⟩
  · rw [tailWords_vector dyn]
    dsimp only
    omega
  · obtain ⟨_, _, _, _, atT, _⟩ := eval s m hp
    rw [atT', eval_sum, atT, atE, ← BitVec.ofNat_add, tailWords_vector dyn]
    dsimp only
    congr 1
    omega

end Omegyu.Compile.Codec
