import Omegyu.Compile.Law.Lower.Literal

/-!
# Arrays of literal values

The array reserves the count and the slots for every element first.
Nested buffers live above this reservation. After each element is built,
its leaves are stored immediately, so wide arrays need no stack of pointers.
-/

namespace Omegyu.Compile.Sim

open LowerM Codec

namespace LiteralArray

variable {c : Ir.Context} {a : Ty} {lo P N : Nat} {p : Ir.Expr}
  {pre : Ir.Scope → Ir.Machine → Prop}

/-- End of the array reservation. Nested allocations start here. -/
def limit (a : Ty) (P N : Nat) := P + 32 + 32 * a.size * N

/-- The header and the already written prefix of the array. -/
structure Filled (c : Ir.Context) (lo : Nat) (pre : Ir.Scope → Ir.Machine → Prop)
    (p : Ir.Expr) (P N : Nat) (a : Ty) (xs : List a.denote) (s : Ir.Scope) (m : Ir.Machine) : Prop where
  before : ∃ old, pre s old ∧ Heap c lo old ∧ old.heap = P ∧ Grown old m
  ptr : p.eval c s.vars = BitVec.ofNat 256 P
  header : m.memory.loadWord P = BitVec.ofNat 256 N
  room : limit a P N ≤ m.heap
  values : ∀ j (lt : j < xs.length), Leaves m.memory (limit a P N) m.heap a xs[j]
    (wordsAt m.memory (P + 32 + 32 * a.size * j) a.size)

theorem Filled.heap {xs : List a.denote} {s : Ir.Scope} {m : Ir.Machine}
    (h : Filled c lo pre p P N a xs s m) : Heap c (limit a P N) m := by
  obtain ⟨old, _, heap, _, grown⟩ := h.before
  exact ⟨h.room, grown.high, (Codec.Heap.grow heap grown).guarded⟩

theorem stable {xs : List a.denote} {n : Nat} (stable : Stable n pre)
    (rp : Sim.Reads n [p]) : Stable n (Filled c lo pre p P N a xs) := by
  intro s m v w lt h
  obtain ⟨old, hp, rest⟩ := h.before
  exact ⟨⟨old, stable s old v w lt hp, rest⟩, Stable.eval rp _ s m v w lt h.ptr,
    h.header, h.room, h.values⟩

/-- Storing the next element preserves all earlier elements and every
allocation above the array. This includes stride zero. -/
theorem push {xs : List a.denote} {x : a.denote} {s : Ir.Scope} {m m' : Ir.Machine}
    {ws : List U256} (h : Filled c lo pre p P N a xs s m) (lt : xs.length < N)
    (grown : Grown m m') (value : Literal (limit a P N) a x m' ws) :
    Filled c lo pre p P N a (xs ++ [x]) s
      { m' with memory := storedAt m'.memory (P + 32 + 32 * a.size * xs.length) ws } := by
  obtain ⟨old, hp, heap, base, prior⟩ := h.before
  let dst := P + 32 + 32 * a.size * xs.length
  let M := storedAt m'.memory dst ws
  have room := h.room
  have stride := Nat.mul_le_mul_left (32 * a.size) (show xs.length + 1 ≤ N from lt)
  rw [Nat.mul_succ] at stride
  have width := Sim.Leaves.length a x ws value
  have stop : dst + 32 * ws.length ≤ limit a P N := by
    unfold dst limit
    rw [width]
    omega
  have kept : ∀ i, limit a P N ≤ i → i < m'.heap → m'.memory i = M i :=
    fun i above _ => (storedAt_outside _ _ _ i (.inr (Nat.le_trans stop above))).symm
  refine ⟨⟨old, hp, heap, base, (prior.trans grown).store fun i low =>
      storedAt_outside _ _ _ _ (.inl (by omega))⟩, h.ptr, ?_, Nat.le_trans room grown.le, ?_⟩
  · change M.loadWord P = _
    rw [show M.loadWord P = m'.memory.loadWord P from
      loadWord_storedAt_outside _ _ _ _ (.inl (by unfold dst; omega))]
    rw [← loadWord_agree (M := m.memory) (fun i _ hi => grown.agree i (by unfold limit at room; omega))]
    exact h.header
  · intro j hj
    change Leaves M _ m'.heap _ _ _
    refine Codec.Leaves.grow kept (Nat.le_refl _) grown.high _ _ _ ?_
    by_cases before : j < xs.length
    · rw [List.getElem_append_left before]
      have step := Nat.mul_le_mul_left (32 * a.size) (show j + 1 ≤ xs.length from before)
      rw [Nat.mul_succ] at step
      have same : wordsAt M (P + 32 + 32 * a.size * j) a.size =
          wordsAt m.memory (P + 32 + 32 * a.size * j) a.size := by
        apply wordsAt_agree
        intro i low hi
        exact (storedAt_outside _ _ _ _ (.inl (by unfold dst; omega))).trans
          (grown.agree i (by unfold limit at room; omega)).symm
      change Leaves _ _ _ _ _ (wordsAt M _ _)
      rw [same]
      exact grown.retains _ _ _ _ (h.values j before)
    · have last : j = xs.length := by simp at hj; omega
      subst j
      rw [List.getElem_append_right (Nat.le_refl _)]
      have payload : wordsAt M dst a.size = ws := by
        have at_ := wordsAt_storedAt m'.memory dst ws 0 a.size (by rw [width, Nat.zero_add]; exact Nat.le_refl _)
        simpa [width, List.take_of_length_le (Nat.le_of_eq width)] using at_
      change Leaves _ _ _ _ _ (wordsAt M dst a.size)
      rw [payload]
      simpa [Literal] using value

/-- Each iteration builds its own value, then writes its leaves to
the next slot. Only the prefix length advances for a zero-sized value. -/
theorem fill (one : a.denote → Use → LowerM Ir.Code)
    (build : ∀ x, Builds c (limit a P N) (one x) (Literal (limit a P N) a x))
    (count : N < 2 ^ 256) (xs ys : List a.denote) (length : xs.length + ys.length = N)
    (g : Lowering) (base : Stable g.nextVar pre) (rp : Sim.Reads g.nextVar [p])
    {post : Lowering → Ir.Outcome → Prop} (oom : ∀ g', Sim.AllowsLimit (post g'))
    {rest : LowerM Ir.Code}
    (cont : ∀ g', g.Le g' → Sat rest g' fun k g₂ =>
      Does c k (Filled c lo pre p P N a (xs ++ ys)) (post g₂)) :
    Sat (constants one p a.size ys xs.length rest) g fun code g' =>
      Does c code (Filled c lo pre p P N a xs) (post g') := by
  induction ys generalizing xs g with
  | nil => simpa only [constants, List.append_nil] using cont g (.refl _)
  | cons y ys ih =>
    have lt : xs.length < N := by simp only [List.length_cons] at length; omega
    simp only [constants]
    refine build y _ g _ (stable base rp) (fun _ _ h => h.heap) oom fun ws g₁ le reads => ?_
    have next := ih (xs ++ [y]) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using length)
      g₁ (base.mono le.vars) (rp.mono le.vars) (fun g' more => by
        simpa only [List.append_assoc, List.singleton_append] using cont g' (le.trans more))
    simp only [List.length_append, List.length_singleton] at next
    refine Sat.bind (next.mono fun k _ does => Sat.pure' ?_)
    rintro s m' ⟨m, h, grown, val⟩
    obtain ⟨old, _, heap, eq, _⟩ := h.before
    have width : ws.length = a.size := by simpa using Sim.Leaves.length _ _ _ val
    have room := h.room
    have high := grown.high
    have more := grown.le
    unfold limit at room
    have step := Nat.mul_le_mul_left (32 * a.size) (show xs.length + 1 ≤ N from lt)
    rw [Nat.mul_succ] at step
    have addr := itemAt_eval c s.vars p (lit xs.length) a.size P xs.length h.ptr rfl
      (by omega) (by omega) (by omega)
    rw [run_storeAt c s k ws _ m' (P + 32 + 32 * a.size * xs.length)
      (fun cl found => by have := heap.guarded cl found; omega)
      (by rw [addr, toNat_lit (by omega)]) (by omega)]
    exact does s _ (push h lt grown val)

/-- Array creation uses an exact count and checks the reservation before
converting its size to a word. -/
theorem array (c : Ir.Context) (lo : Nat) (a : Ty) (xs : List a.denote)
    (build : ∀ floor x, Builds c floor (constant a x) (Literal floor a x)) :
    Builds c lo (constant (.array a) xs) (Literal lo (.array a) xs) := by
  intro post use g pre stable₀ heap oom cont
  let size := 32 + 32 * a.size * xs.length
  simp only [constant]
  refine Sat.counted' fun count => ?_
  unfold needsSpace
  refine Sat.ite' (fun small => ?_) (fun over =>
    Sat.pure' fun _ _ _ => oom _ _ (Nat.lt_of_not_ge over))
  have fits : size < 2 ^ 64 := Nat.lt_succ_of_le small
  refine allocate_does (c := c) (post := post) _ size lo _ g pre stable₀ (Codec.Reads.lit _)
    (fun s m h => ⟨rfl, by unfold size; rw [Nat.mul_assoc]; omega, by omega, heap s m h⟩)
    (fun _ _ _ exceeds g => oom g _ exceeds) fun p g₁ le rp => ?_
  refine Sat.bind ((Sat.forall (ι := Nat) 0 fun P =>
    fill (P := P) (lo := lo) (constant a) (build _) count [] xs (by simp)
      g₁ (stable₀.mono le.vars) rp oom ?_).mono fun k _ runs => Sat.pure' ?_)
  · intro g₂ more
    refine (cont [p] g₂ (le.trans more) (rp.mono more.vars)).mono fun _ _ does => does.weaken ?_
    intro s m h
    obtain ⟨old, hp, bound, eq, grown⟩ := h.before
    have low := bound.low
    have high := bound.high
    refine ⟨old, hp, grown, ?_⟩
    simp only [List.map_cons, List.map_nil, h.ptr]
    refine ⟨_, rfl, ?_⟩
    rw [toNat_lit (by omega)]
    refine ⟨by omega, h.room, grown.high, by rw [h.header, toNat_lit count], ?_⟩
    intro j lt
    exact Codec.Leaves.lower (by unfold limit; omega) _ _ _ (h.values j lt)
  · rintro s m ⟨old, hp, bound, grown, _, ptr, top⟩
    have addr : (p.eval c s.vars).toNat = old.heap := by
      rw [ptr, toNat_lit (by have := bound.high; omega)]
    simp only [Ir.Code.run, addr, hit_above bound.guarded, Bool.false_eq_true,
      ↓reduceIte, Codec.eval_lit]
    refine runs old.heap s _ ⟨⟨old, hp, bound, rfl, grown.store ?_⟩, ptr, ?_, ?_, ?_⟩
    · exact fun i lt => Ir.Memory.write_apart _ (.inl lt)
    · exact loadWord_storeWord_self _ _ _
    · change limit a old.heap xs.length ≤ m.heap
      unfold limit
      unfold size at top
      omega
    · intro j lt; cases lt

end LiteralArray
end Omegyu.Compile.Sim
