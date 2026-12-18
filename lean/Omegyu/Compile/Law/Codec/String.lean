import Omegyu.Compile.Law.Codec.Payload

/-!
# Reading ABI byte strings from calldata and memory

A string starts where the preceding tails end. Its length word and padded
bytes must fit in the payload. The decoder checks the high padding bytes
of the last load, then takes a pointer to the checked range.

Mutation checks. Disabling the length guard, converting padding to bits
with a shift of two, and comparing the offset to the base each break
`string_does`.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- The code goes on with a pointer to the length word and the exact
end of the padded string, or rejects invalid input. A calldata copy can
run out of memory. -/
theorem string_does {c : Ir.Context} (d : Payload c) {post : Lowering → Ir.Outcome → Prop}
    (base head tail : Ir.Expr) (b h t f : Nat) (buf : Buffer)
    (use : List Ir.Expr → Ir.Expr → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop) (vars : d.vars ≤ g.nextVar)
    (stable : Stable g.nextVar pre) (grows : GrowStable pre)
    (readsBase : Sim.Reads g.nextVar [base]) (readsHead : Sim.Reads g.nextVar [head])
    (readsTail : Sim.Reads g.nextVar [tail])
    (eval : ∀ s m, pre s m → d.stop < 2 ^ 64 ∧ d.Ready buf b s m ∧
      base.eval c s.vars = BitVec.ofNat 256 b ∧ head.eval c s.vars = BitVec.ofNat 256 (b + h) ∧
      tail.eval c s.vars = BitVec.ofNat 256 t ∧ b + h + 32 ≤ d.stop ∧
      b + t ≤ d.stop ∧ Heap c f m ∧ buf.Safe c f)
    (bad : (∃ s m, pre s m) → ¬ (d.word (b + h) = BitVec.ofNat 256 t ∧
      ∃ v, TextOk d.bytes (b + t) d.stop v) → ∀ g', post g' (.reverted .empty))
    (oom : ∀ g', Sim.AllowsLimit (post g'))
    (cont : ∀ p t' g₁, g.Le g₁ → Sim.Reads g₁.nextVar [p] → Sim.Reads g₁.nextVar [t'] →
      Sat (use [p] t') g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
        d.word (b + h) = BitVec.ofNat 256 t ∧
        ∃ v, TextOk d.bytes (b + t) d.stop v ∧
          (∀ M, (∀ i, buf.Keeps f m.heap i → m.memory i = M i) →
            Text M buf.lo m.heap (p.eval c s.vars).toNat v) ∧
          t'.eval c s.vars = BitVec.ofNat 256 (t + (32 * chunks v.length + 32))) (post g₂)) :
    Sat (string d.source base head tail use) g fun code g' => Does c code pre (post g') := by
  let D := d.bytes
  let Z := d.stop
  let a := b + t
  let L := (wordOf D a).toNat
  have cL : chunks L = (L + 31) / 32 := rfl
  have noText (ex : ∃ s m, pre s m) (no : ¬ ∃ v, TextOk D a Z v) :
      ∀ g', post g' (.reverted .empty) :=
    bad ex fun ⟨_, found⟩ => no found
  have bounds (ex : ∃ s m, pre s m) : Z < 2 ^ 64 ∧ a ≤ Z := by
    obtain ⟨s, m, hp⟩ := ex
    obtain ⟨small, _, _, _, _, _, within, _⟩ := eval s m hp
    exact ⟨small, within⟩
  have stop {s m} (hp : pre s m) : d.source.stop.eval c s.vars = BitVec.ofNat 256 Z :=
    (eval s m hp).2.1.stopEval
  unfold string
  refine d.offset_does head tail (b + h) t f buf _ g pre vars stable readsHead
    (fun s m hp => ?_) (fun ex no => bad ex fun ok => no ok.1) fun g₀ le₀ => ?_
  · obtain ⟨fits, ready, _, hh, ht, within, _, _, safe⟩ := eval s m hp
    exact ⟨ready.later (by omega), fits, hh, ht, within, safe⟩
  let pre₁ s m := pre s m ∧ d.word (b + h) = BitVec.ofNat 256 t
  refine named_does (pre := pre₁) ((stable.mono le₀.vars).and (Stable.const _))
    (Reads.sum (readsBase.mono le₀.vars) (readsTail.mono le₀.vars)) fun start g₁ next₁ readsStart => ?_
  have le₁ := le₀.trans next₁
  let pre₂ s m := pre₁ s m ∧ start.eval c s.vars = BitVec.ofNat 256 a
  refine (?_ : Sat _ g₁ fun code g' => Does c code pre₂ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨hp, same⟩ => ⟨hp, by
      obtain ⟨_, _, hb, _, ht, _⟩ := eval s m hp.1
      rw [same, eval_sum, hb, ht, BitVec.ofNat_add]⟩
  have stable₂ : Stable g₁.nextVar pre₂ :=
    Stable.var (Stable.and (stable.mono le₁.vars) (Stable.const _)) readsStart _
  -- The length word lies within the data.
  refine check_sat ?_ ?_
  · intro ⟨s, m, hp, nz⟩
    refine noText ⟨s, m, hp.1.1⟩ fun ⟨v, ok⟩ => nz ?_
    have ends := ok.2
    obtain ⟨small, within⟩ := bounds ⟨s, m, hp.1.1⟩
    rw [gt_eval, eval_plus, hp.2, ← BitVec.ofNat_add, toNat_lit (by omega)]
    rw [stop hp.1.1, toNat_lit (by omega)]
    omega
  let pre₃ s m := pre₂ s m ∧ a + 32 ≤ Z
  refine (?_ : Sat _ g₁ fun code g' => Does c code pre₃ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨hp, z⟩ => ⟨hp, by
      obtain ⟨small, _⟩ := bounds ⟨s, m, hp.1.1⟩
      rw [gt_eval, eval_plus, hp.2, ← BitVec.ofNat_add, toNat_lit (by omega), stop hp.1.1,
        toNat_lit (by omega)] at z
      exact z⟩
  -- The length.
  refine d.namedWord_does start a f buf _ g₁ pre₃ (Nat.le_trans vars le₁.vars)
    (stable₂.and (Stable.const _)) readsStart (fun s m hp => ?_) fun length g₂ le₂ readsLength => ?_
  · obtain ⟨fits, r, _, _, _, _, _, _, safe⟩ := eval s m hp.1.1.1
    exact ⟨r.later (by unfold a; omega), fits, hp.1.2, hp.2, safe⟩
  let pre₄ s m := pre₃ s m ∧ length.eval c s.vars = BitVec.ofNat 256 L
  refine (?_ : Sat _ g₂ fun code g' => Does c code pre₄ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨hp, same⟩ => ⟨hp, by
      rw [same, d.word_eq]
      exact word_lit _⟩
  have stable₄ : Stable g₂.nextVar pre₄ :=
    Stable.var (Stable.and (stable₂.mono le₂.vars) (Stable.const _)) readsLength _
  have Lsmall : L < 2 ^ 256 := (wordOf D a).isLt
  refine check_sat ?_ ?_
  · intro ⟨s, m, hp, nz⟩
    obtain ⟨small, _⟩ := bounds ⟨s, m, hp.1.1.1.1⟩
    refine noText ⟨s, m, hp.1.1.1.1⟩ fun found => nz ?_
    rw [gt_eval, hp.2, stop hp.1.1.1.1, toNat_lit Lsmall, toNat_lit (by omega)]
    exact ((text_iff D a Z small).mp found).1.1
  let pre₅ s m := pre₄ s m ∧ L ≤ Z
  refine (?_ : Sat _ g₂ fun code g' => Does c code pre₅ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨hp, z⟩ => ⟨hp, by
      obtain ⟨small, _⟩ := bounds ⟨s, m, hp.1.1.1.1⟩
      rw [gt_eval, hp.2, stop hp.1.1.1.1, toNat_lit Lsmall, toNat_lit (by omega)] at z
      exact z⟩
  -- The bytes the string takes.
  refine named_does (Stable.and stable₄ (Stable.const _)) (Reads.span readsLength)
    fun size g₃ le₃ readsSize => ?_
  let n := 32 * chunks L + 32
  let pre₆ s m := pre₅ s m ∧ size.eval c s.vars = BitVec.ofNat 256 n
  refine (?_ : Sat _ g₃ fun code g' => Does c code pre₆ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨hp, same⟩ => ⟨hp, by
      obtain ⟨small, _⟩ := bounds ⟨s, m, hp.1.1.1.1.1⟩
      rw [same, span_eval c s.vars length L hp.1.2 (by omega)]⟩
  have stable₆ : Stable g₃.nextVar pre₆ :=
    Stable.var (Stable.and (stable₄.mono le₃.vars) (Stable.const _)) readsSize _
  have readsStart₃ := readsStart.mono (Nat.le_trans le₂.vars le₃.vars)
  have readsLength₃ := readsLength.mono le₃.vars
  refine check_sat ?_ ?_
  · intro ⟨s, m, hp, nz⟩
    obtain ⟨small, within⟩ := bounds ⟨s, m, hp.1.1.1.1.1.1⟩
    have Lle : L ≤ Z := hp.1.2
    refine noText ⟨s, m, hp.1.1.1.1.1.1⟩ fun found => nz ?_
    have ends : a + 32 + 32 * chunks L ≤ Z := ((text_iff D a Z small).mp found).1.2
    show Ir.Expr.eval c s.vars (.bin .gt (.bin .add start size) d.source.stop) = 0
    rw [gt_eval]
    show (start.eval c s.vars + size.eval c s.vars).toNat ≤ _
    rw [hp.1.1.1.1.2, hp.2, ← BitVec.ofNat_add, stop hp.1.1.1.1.1.1, toNat_lit (by omega),
      toNat_lit (by omega)]
    omega
  let pre₇ s m := pre₆ s m ∧ a + n ≤ Z
  refine (?_ : Sat _ g₃ fun code g' => Does c code pre₇ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨hp, z⟩ => ⟨hp, by
      obtain ⟨small, within⟩ := bounds ⟨s, m, hp.1.1.1.1.1.1⟩
      have Lle : L ≤ Z := hp.1.2
      rw [gt_eval] at z
      change (start.eval c s.vars + size.eval c s.vars).toNat ≤ _ at z
      rw [hp.1.1.1.1.2, hp.2, ← BitVec.ofNat_add, stop hp.1.1.1.1.1.1, toNat_lit (by omega),
        toNat_lit (by omega)] at z
      exact z⟩
  -- The load may cross the end of the input. Only its high padding bytes matter.
  let off := Ir.Expr.bin .add (plus start 32) length
  have stable₇ : Stable g₃.nextVar pre₇ := stable₆.and (Stable.const _)
  have pad : padOf L ≤ 32 := by unfold padOf; omega
  refine d.padding_does off (a + 32 + L) (padOf L) f buf _ g₃ pre₇ stable₇ pad
    (fun s m hp => ?_) fun w g₄ next₄ => ?_
  · obtain ⟨fits, r, _, _, _, _, _, _, safe⟩ := eval s m hp.1.1.1.1.1.1.1
    have ends := hp.2
    have startEq := hp.1.1.1.1.1.2
    have lenEq := hp.1.1.1.2
    refine ⟨r.later (by unfold a; omega), fits, ?_, ?_, safe⟩
    · show (plus start 32).eval c s.vars + length.eval c s.vars = _
      rw [eval_plus, startEq, lenEq, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    · have := padOf_add L
      change a + (32 * ((L + 31) / 32) + 32) ≤ d.stop at ends
      omega
  refine check_sat ?_ ?_
  · intro ⟨s, m, ⟨hp, check⟩, nz⟩
    obtain ⟨small, within⟩ := bounds ⟨s, m, hp.1.1.1.1.1.1.1⟩
    refine noText ⟨s, m, hp.1.1.1.1.1.1.1⟩ fun found => nz ?_
    rw [padding_eval c s.vars length _ L hp.1.1.1.2 Lsmall]
    exact check.mpr ((text_iff D a Z small).mp found).2
  let pre₈ s m := pre₇ s m ∧ ∀ i < padOf L, D (a + 32 + L + i) = 0
  refine (?_ : Sat _ g₄ fun code g' => Does c code pre₈ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨⟨hp, check⟩, z⟩ => ⟨hp, by
      rw [padding_eval c s.vars length _ L hp.1.1.1.2 Lsmall] at z
      exact check.mp z⟩
  have stable₈ : Stable g₄.nextVar pre₈ := (stable₇.mono next₄.vars).and (Stable.const _)
  have grows₈ : GrowStable pre₈ :=
    GrowStable.and (GrowStable.and (GrowStable.and (GrowStable.and (GrowStable.and
      (GrowStable.and (GrowStable.and (GrowStable.and grows _) _) _) _) _) _) _) _
  -- Obtain the pointer, by copy or in place.
  refine d.span_does start size a n f buf _ g₄ pre₈ stable₈ grows₈
    (readsStart₃.mono next₄.vars) (readsSize.mono next₄.vars) (fun s m hp => ?_) oom
      fun p g₅ next₅ readsP => ?_
  · obtain ⟨fits, ready, _, _, _, _, _, heap, safe⟩ := eval s m hp.1.1.1.1.1.1.1.1
    exact ⟨ready.later (by unfold a; omega), fits, hp.1.1.1.1.1.1.2, hp.1.1.2, by omega, hp.1.2,
      heap, safe⟩
  let pre₉ s m := pre₈ s m ∧ ∃ P, buf.lo ≤ P ∧ p.eval c s.vars = BitVec.ofNat 256 P ∧
    P + n ≤ m.heap ∧ (P + n ≤ buf.stop ∨ f ≤ P) ∧ ∀ j < n, m.memory (P + j) = D (a + j)
  have stable₉ : Stable g₅.nextVar pre₉ := fun s m v w le ⟨h₈, P, low, at_, rest⟩ =>
    ⟨stable₈.mono next₅.vars s m v w le h₈, P, low,
      ((Stable.eval (c := c) readsP _) s m v w le rfl).trans at_, rest⟩
  have late := next₄.trans next₅
  have all := le₁.trans (le₂.trans (le₃.trans late))
  refine named_does stable₉ (Reads.sum (readsTail.mono all.vars) (readsSize.mono late.vars))
    fun t' g₆ next₆ readsT' => ?_
  refine (cont p t' g₆ (all.trans next₆) (readsP.mono next₆.vars) readsT').mono
    fun k _ does => does.weaken ?_
  intro s m ⟨⟨hp, P, low, at_, top, inside, copied⟩, same⟩
  have hpre := hp.1.1.1.1.1.1.1.1
  obtain ⟨small, _, _, _, ht, _, _, heapNow, _⟩ := eval s m hpre
  have Lle : L ≤ Z := hp.1.1.1.2
  have ends : a + (32 * ((L + 31) / 32) + 32) ≤ Z := hp.1.2
  have found : ∃ v, TextOk D a Z v :=
    (text_iff D a Z small).mpr ⟨⟨Lle, show a + 32 + 32 * ((L + 31) / 32) ≤ Z by omega⟩, hp.2⟩
  obtain ⟨v, ok⟩ := found
  have length : v.length = L := by rw [text_unique small ok, length_bytesOf]
  refine ⟨hpre, hp.1.1.1.1.1.1.1.2, v, ok, ?_, ?_⟩
  · intro M agree
    have high := heapNow.high
    rw [at_, toNat_lit (by omega)]
    have kept : ∀ j < n, M (P + j) = D (a + j) := by
      intro j hj
      rw [← agree _ ⟨by omega, by omega, by omega⟩, copied _ hj]
    refine Text.grow (fun _ _ _ => rfl) top high ?_
    unfold n at *
    rw [← length] at kept ⊢
    exact text_of_copy ok low (by rw [length]; omega) kept
  · rw [same, eval_sum, ht, hp.1.1.2, ← BitVec.ofNat_add, length]

end Omegyu.Compile.Codec
