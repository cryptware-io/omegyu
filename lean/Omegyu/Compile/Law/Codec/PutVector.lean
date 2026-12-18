import Omegyu.Compile.Law.Codec.PutNested

/-!
# Writing fixed arrays of dynamic values

`eachOut_does`: `eachOut` writing dynamic values in turn, each with `put`,
writes their offsets (`Abi.offsets`) as heads and their encodings one after
the other as tails.  `putLaw_vector`: a fixed array of dynamic values is
written as a nested encoding of those heads and tails.

Mutation checks on the isolated encoder. Advancing the index by two breaks
`eachOut_does`. Starting at index one breaks `putLaw_vector`.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- `Leaves` of the values of a list, `a.size` words each, in turn. -/
def LeavesSeq (M : Ir.Memory) (lo heap : Nat) (a : Ty) : List a.denote → List U256 → Prop
  | [], _ => True
  | x :: xs, ws =>
    Leaves M lo heap a x (ws.take a.size) ∧ LeavesSeq M lo heap a xs (ws.drop a.size)

theorem LeavesSeq.wrote {m₀ m : Ir.Machine} {R : Nat → Prop} {lo : Nat} {a : Ty}
    (w : Wrote m₀ m R) (above : ∀ i, R i → m₀.heap ≤ i) (high : m₀.heap < 2 ^ 64) :
    (xs : List a.denote) → (ls : List U256) → LeavesSeq m₀.memory lo m₀.heap a xs ls →
      LeavesSeq m.memory lo m.heap a xs ls
  | [], _, _ => trivial
  | _ :: xs, _, ⟨first, rest⟩ =>
    ⟨Leaves.wrote w above high first, LeavesSeq.wrote w above high xs _ rest⟩

/-- The leaves of a fixed array's values, each by its index, in turn. -/
theorem leavesSeq_of {M : Ir.Memory} {lo heap : Nat} {a : Ty} :
    (xs : List a.denote) → (ws : List U256) →
    (∀ i (lt : i < xs.length), Leaves M lo heap a xs[i] ((ws.drop (i * a.size)).take a.size)) →
      LeavesSeq M lo heap a xs ws
  | [], _, _ => trivial
  | x :: xs, ws, each => by
    have first := each 0 (by simp)
    rw [Nat.zero_mul, List.drop_zero] at first
    refine ⟨first, leavesSeq_of xs _ fun i lt => ?_⟩
    have := each (i + 1) (by simp; omega)
    simpa only [List.getElem_cons_succ, List.drop_drop, Nat.succ_mul, Nat.add_comm] using this

/-- What writing values in turn needs where it starts: the values at `Bi`,
the first head at `Bi + h`, the tails from `Bi + 32 * Tw`. -/
def EachPre (c : Ir.Context) (ws : List Ir.Expr) (inner tail : Ir.Expr) (a : Ty)
    (xs : List a.denote) (ls : List U256) (Bi h Tw lo : Nat) (s : Ir.Scope) (m : Ir.Machine) :
    Prop :=
  inner.eval c s.vars = BitVec.ofNat 256 Bi ∧ tail.eval c s.vars = BitVec.ofNat 256 (32 * Tw) ∧
    ws.map (·.eval c s.vars) = ls ∧ LeavesSeq m.memory lo m.heap a xs ls ∧
    (∀ g, c.cells = some g → g.hi ≤ lo) ∧ lo ≤ m.heap ∧ m.heap < 2 ^ 64 ∧ m.heap ≤ Bi ∧
    h + 32 * xs.length ≤ 32 * Tw ∧ Bi + 32 * Tw + 32 * (xs.map a.abi).flatten.length < 2 ^ 256

/-- Dynamic values written in turn: their offsets in the head from
`Bi + h`, their encodings in the tail from `Bi + 32 * Tw`. -/
theorem eachOut_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} {a : Ty}
    (dyn : a.dynamic = true) (small : a.small = true) (ih : PutLaw a) (inner : Ir.Expr)
    (Bi lo : Nat) :
    (xs : List a.denote) → (n k h Tw : Nat) → (ws : List Ir.Expr) → (ls : List U256) →
    (tail : Ir.Expr) → (use : Ir.Expr → LowerM Ir.Code) → (g : Lowering) →
    (pre : Ir.Scope → Ir.Machine → Prop) → xs.length = n → h = 32 * k →
    Stable g.nextVar pre → Sim.Reads g.nextVar ws → Sim.Reads g.nextVar [inner] →
    Sim.Reads g.nextVar [tail] →
    (∀ s m, pre s m → EachPre c ws inner tail a xs ls Bi h Tw lo s m) →
    (∀ t' g₁, g.Le g₁ → Sim.Reads g₁.nextVar [t'] →
      Sat (use t') g₁ fun code g₂ => Does c code
        (Puts c pre Bi h Tw (Abi.offsets (xs.map a.abi) Tw) (xs.map a.abi).flatten t')
        (post g₂)) →
    Sat (eachOut (fun k ws => put a ws inner (plus inner (32 * k))) a.size k n ws tail use) g
      fun code g' => Does c code pre (post g')
  | [], n, k, h, Tw, ws, ls, tail, use, g, pre, len, _, _, _, _, readsTail, eval, cont => by
    subst len
    simp only [List.length_nil, eachOut]
    exact (cont tail g (.refl g) readsTail).mono fun code g₂ does =>
      does.weaken fun s m hp => Puts.none hp (eval s m hp).2.1
  | x :: xs, n, k, h, Tw, ws, ls, tail, use, g, pre, len, hk, stable, readsWs, readsInner,
    readsTail, eval, cont => by
    subst len hk
    have hs : a.headSize = 1 := by simp [Ty.headSize, dyn]
    have tw : tailWords a x = (a.abi x).length := tailWords_dynamic dyn x
    simp only [List.length_cons, eachOut]
    refine ih (ws.take a.size) inner (plus inner (32 * k)) tail x (ls.take a.size) Bi (32 * k)
      (32 * Tw) lo _ g pre small stable (Reads.take readsWs _) readsInner
      (Reads.plus readsInner _) readsTail (fun s m hp => ?_) fun t' g₁ le₁ readsT => ?_
    · obtain ⟨atInner, atTail, evals, ⟨leaves, _⟩, clear, low, high, above, before, fits⟩ :=
        eval s m hp
      simp only [List.length_cons] at before
      simp only [List.map_cons, List.flatten_cons, List.length_append] at fits
      refine ⟨atInner, by rw [eval_plus, atInner, ← BitVec.ofNat_add], atTail,
        by rw [List.map_take, evals], leaves, clear, low, high, above, by rw [hs]; omega,
        by rw [tw]; omega⟩
    · refine eachOut_does dyn small ih inner Bi lo xs xs.length (k + 1)
        (32 * k + 32 * a.headSize) (Tw + tailWords a x) (ws.drop a.size) (ls.drop a.size) t' use
        g₁ (Put c pre a x Bi (32 * k) (32 * Tw) t') rfl (by rw [hs]; omega)
        (Put.stable (stable.mono le₁.vars) readsT) (Reads.drop (readsWs.mono le₁.vars) _)
        (readsInner.mono le₁.vars) readsT (fun s m put => ?_) fun t'' g₂ le₂ readsT' => ?_
      · obtain ⟨m₀, hp, wrote, _, _, at_⟩ := put
        obtain ⟨atInner, _, evals, ⟨_, leaves⟩, clear, low, high, above, before, fits⟩ :=
          eval s m₀ hp
        have heap : m.heap = m₀.heap := by rw [wrote.rest]
        simp only [List.length_cons] at before
        simp only [List.map_cons, List.flatten_cons, List.length_append] at fits
        unfold Spans Within at wrote
        refine ⟨atInner, by rw [at_]; congr 1; omega, by rw [List.map_drop, evals],
          LeavesSeq.wrote wrote (fun i r => by omega) high xs _ leaves, clear, by omega,
          by omega, by omega, by rw [hs]; omega, by rw [tw]; omega⟩
      · refine (cont t'' g₂ (le₁.trans le₂) readsT').mono fun code g₃ does =>
          does.weaken fun s m both => ?_
        obtain ⟨m₁, ⟨m₀, hp, rest₁⟩, rest₂⟩ := both
        obtain ⟨_, _, _, _, _, _, _, _, before, _⟩ := eval s m₀ hp
        simp only [List.length_cons] at before
        have heads : Abi.offsets ((x :: xs).map a.abi) Tw =
            headOf a x (32 * Tw) ++ Abi.offsets (xs.map a.abi) (Tw + tailWords a x) := by
          simp [Abi.offsets, headOf, dyn, tw]
        have tails : ((x :: xs).map a.abi).flatten = tailOf a x ++ (xs.map a.abi).flatten := by
          simp [tailOf, dyn]
        rw [heads, tails]
        refine Puts.then (t' := t') ?_ ?_
        · rw [length_headOf, length_offsets, hs, List.length_map]
          omega
        · rw [length_headOf, length_tailOf]
          exact ⟨m₁, put_puts ⟨m₀, hp, rest₁⟩, rest₂⟩

/-- A fixed array of dynamic values: its offset in the head, then the
offsets of its values and their encodings from where it starts. -/
theorem putLaw_vector {a : Ty} {n : Nat} {p : 0 < n} (dyn : a.dynamic = true) (ih : PutLaw a) :
    PutLaw (.vector a n p) := by
  intro c post ws base head tail x ls B h T lo use g pre small stable readsWs readsBase _
    readsTail eval cont
  have smallA : a.small = true := by
    simp only [Ty.small, Bool.and_eq_true] at small
    exact small.2
  have dyn' : (Ty.vector a n p).dynamic = true := dyn
  have hs : (Ty.vector a n p).headSize = 1 := by simp [Ty.headSize, dyn']
  have count : (x.1.map a.abi).length = n := by rw [List.length_map, x.2]
  have abi : (Ty.vector a n p).abi x =
      Abi.offsets (x.1.map a.abi) n ++ (x.1.map a.abi).flatten := by
    simp only [Ty.abi, Abi.sequence, dyn, ↓reduceIte, count]
  have len : (Abi.offsets (x.1.map a.abi) n).length = n := by rw [length_offsets, count]
  have tw : tailWords (.vector a n p) x = n + (x.1.map a.abi).flatten.length := by
    rw [tailWords_dynamic dyn', abi, List.length_append, len]
  simp only [put, dyn, ↓reduceIte]
  refine nestedOut_does base head tail _ use B h T n (Abi.offsets (x.1.map a.abi) n)
    (x.1.map a.abi).flatten g pre stable readsBase readsTail len (fun s m hp => ?_)
    (fun inner g₁ pre₁ k le₁ readsInner stable₁ facts law => ?_)
    fun t' g₁ le₁ readsT => (cont t' g₁ le₁ readsT).mono fun k g₂ does =>
      does.weaken fun s m nested => put_of_nested dyn' abi len nested
  · obtain ⟨atBase, atHead, atTail, _, _, clear, low, _, above, before, fits⟩ := eval s m hp
    rw [hs] at before
    rw [tw] at fits
    exact ⟨atBase, atHead, atTail, fun g found => by have := clear g found; omega, before, fits⟩
  · refine eachOut_does dyn smallA ih inner (B + T) lo x.1 n 0 0 n ws ls (lit (32 * n)) k g₁
      pre₁ x.2 rfl stable₁ (readsWs.mono le₁.vars) readsInner (Reads.lit _)
      (fun s m h₁ => ?_) law
    obtain ⟨m₀, hp, rfl, atInner⟩ := facts s m h₁
    obtain ⟨_, _, _, evals, ⟨_, leaves⟩, clear, low, high, above, before, fits⟩ := eval s m₀ hp
    rw [tw] at fits
    refine ⟨atInner, eval_lit _ _ _, evals,
      LeavesSeq.wrote (Wrote.storeWord m₀ (B + h) _) (fun i r => by unfold Within at r; omega)
        high x.1 ls (leavesSeq_of x.1 ls leaves), clear, low, high, by simp only; omega,
      by rw [x.2]; omega, by omega⟩

end Omegyu.Compile.Codec
