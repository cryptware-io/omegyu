import Omegyu.Compile.Law.Codec.ArrayDynamic
import Omegyu.Compile.Law.Codec.Nested

/-!
# Checking an array's offset and count

The count must fit the data. If elements take no words, the tighter
bound is the number of words in the payload. The proof uses the
count read from the actual payload even on malformed inputs.

Mutation check: the extracted array branch passes with its original code.
Comparing the offset to the base instead of the tail breaks the first guard
of `componentLaw_array`. Allowing a zero-word element per byte instead of per
word breaks the count guard. The recursive `componentLaw` and `decodeOk`
in `All.lean` require this case.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

theorem counted_of_lay {c : Ir.Context} {d : Payload c} {a : Ty} {b h t : Nat}
    (fits : d.stop < 2 ^ 64) {xs : List a.denote}
    (lay : Payload.Lays d b (.array a) xs h t) : Counted d a b h t xs.length := by
  simp only [Payload.Lays, Lay] at lay
  obtain ⟨first, count, most, rest⟩ := lay
  refine ⟨fits, first, count, ?_, ?_⟩
  · split at rest <;> omega
  · split
    · exact most ‹_›
    · next pos =>
      have := Nat.le_mul_of_pos_right xs.length (Nat.pos_of_ne_zero pos)
      split at rest <;> omega

/-- The checks before the loop enforce the exact offset, availability
of the count word, and the ABI bound on the number of elements. -/
theorem componentLaw_array (a : Ty) (ih : ComponentLaw a) : ComponentLaw (.array a) := by
  intro c post d base head tail b h t fence buf use g pre vars small stable grows readsBase readsHead readsTail
    eval bad oom cont
  rw [Ty.small] at small
  let A := b + t
  let N := (d.word A).toNat
  have valid {s m} (hp : pre s m) {xs : List a.denote} (lay : Payload.Lays d b (.array a) xs h t) :
      Counted d a b h t N := by
    have ok := counted_of_lay (eval s m hp).1 lay
    have same : N = xs.length := by
      unfold N A
      rw [ok.count, toNat_lit (by have := ok.small; omega)]
    rw [same]
    exact ok
  rw [component]
  refine d.offset_does head tail (b + h) t fence buf _ g pre vars stable readsHead
    (fun s m hp => ?_) (fun ex no => bad ex fun ⟨_, lay⟩ => no lay.1) fun g₀ le₀ => ?_
  · obtain ⟨fits, ready, _, hh, ht, within, _, _, safe⟩ := eval s m hp
    exact ⟨ready.later (by omega), fits, hh, ht, within, safe⟩
  let pre₁ s m := pre s m ∧ d.word (b + h) = BitVec.ofNat 256 t
  refine named_does (pre := pre₁) ((stable.mono le₀.vars).and (Stable.const _))
    (Reads.sum (readsBase.mono le₀.vars) (readsTail.mono le₀.vars)) fun start g₁ next₁ readsStart => ?_
  have le₁ := le₀.trans next₁
  let pre₂ (s : Ir.Scope) m := pre₁ s m ∧ start.eval c s.vars = BitVec.ofNat 256 A
  refine (?_ : Sat _ g₁ fun code g' => Does c code pre₂ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨hp, same⟩ => ⟨hp, by
      obtain ⟨_, _, hb, _, ht, _⟩ := eval s m hp.1
      rw [same, eval_sum, hb, ht, ← BitVec.ofNat_add]⟩
  have within {s m} (hp : pre₂ s m) :
      (Ir.Expr.bin .gt (plus start 32) d.source.stop).eval c s.vars = 0 ↔
        A + 32 ≤ d.stop := by
    obtain ⟨fits, r, _, _, _, _, ends, _⟩ := eval s m hp.1.1
    rw [gt_eval, eval_plus, hp.2, ← BitVec.ofNat_add, r.stopEval, toNat_lit (by omega),
      toNat_lit (by omega)]
  refine check_sat (fun ⟨s, m, hp, nz⟩ => bad ⟨s, m, hp.1.1⟩ fun ⟨_, lay⟩ =>
    nz ((within hp).mpr (valid hp.1.1 lay).room)) ?_
  let pre₃ s m := pre₂ s m ∧ A + 32 ≤ d.stop
  have stable₂ : Stable g₁.nextVar pre₂ :=
    Stable.var ((stable.mono le₁.vars).and (Stable.const _)) readsStart _
  refine (?_ : Sat _ g₁ fun code g' => Does c code pre₃ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨hp, z⟩ => ⟨hp, (within hp).mp z⟩
  refine d.namedWord_does start A fence buf _ g₁ pre₃ (Nat.le_trans vars le₁.vars)
    (stable₂.and (Stable.const _)) readsStart (fun s m hp => ?_) fun count g₂ le₂ readsCount => ?_
  · obtain ⟨fits, r, _, _, _, _, _, _, safe⟩ := eval s m hp.1.1.1
    exact ⟨r.later (by unfold A; omega), fits, hp.1.2, hp.2, safe⟩
  let pre₄ (s : Ir.Scope) m := pre₃ s m ∧ count.eval c s.vars = BitVec.ofNat 256 N
  refine (?_ : Sat _ g₂ fun code g' => Does c code pre₄ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨hp, same⟩ => ⟨hp, by
      rw [same]
      exact word_lit _⟩
  let most := if a.size = 0 then d.limit else d.stop
  have bound {s m} (hp : pre₄ s m) :
      (Ir.Expr.bin .gt count (if a.size = 0 then d.source.words else d.source.stop)).eval
        c s.vars = 0 ↔ N ≤ most := by
    obtain ⟨fits, r, _⟩ := eval s m hp.1.1.1.1
    have boundEq : (if a.size = 0 then d.source.words else d.source.stop).eval c s.vars =
        BitVec.ofNat 256 most := by
      unfold most
      split
      · exact r.wordsEval fits
      · exact r.stopEval
    rw [gt_eval, hp.2, boundEq, toNat_lit (show N < 2 ^ 256 from
      (d.word A).isLt), toNat_lit (by
        unfold most
        split
        · unfold Payload.limit; omega
        · omega)]
  let ready s m := pre₄ s m ∧ N ≤ most
  have stable₄ : Stable g₂.nextVar pre₄ :=
    Stable.var ((stable₂.mono le₂.vars).and (Stable.const _)) readsCount _
  have sr : Stable g₂.nextVar ready := stable₄.and (Stable.const _)
  have gr : GrowStable ready :=
    fun s m m' ⟨⟨⟨⟨⟨hp, off⟩, hs⟩, room⟩, hc⟩, few⟩ grown =>
      ⟨⟨⟨⟨⟨grows s m m' hp grown, off⟩, hs⟩, room⟩, hc⟩, few⟩
  have facts (s : Ir.Scope) m (hp : ready s m) :
      Counted d a b h t N ∧ start.eval c s.vars = BitVec.ofNat 256 A ∧
        count.eval c s.vars = BitVec.ofNat 256 N ∧ tail.eval c s.vars = BitVec.ofNat 256 t ∧
        Heap c fence m ∧ buf.Safe c fence ∧ d.Ready buf b s m := by
    obtain ⟨⟨⟨⟨⟨h₀, off⟩, hs⟩, room⟩, hc⟩, few⟩ := hp
    obtain ⟨fits, r, _, _, ht, _, _, heap⟩ := eval s m h₀
    exact ⟨⟨fits, off, ((BitVec.ofNat_toNat 256 _).trans (BitVec.setWidth_eq _)).symm,
      room, few⟩, hs, hc, ht, heap.1, heap.2, r⟩
  have fail (ex : ∃ s m, ready s m) := bad (show ∃ s m, pre s m by
    obtain ⟨s, m, hp⟩ := ex
    exact ⟨s, m, hp.1.1.1.1.1⟩)
  have le := le₁.trans le₂
  dsimp only
  split
  all_goals
    refine check_sat (fun ⟨s, m, hp, nz⟩ => bad ⟨s, m, hp.1.1.1.1⟩ fun ⟨_, lay⟩ =>
      nz ((bound hp).mpr (valid hp.1.1.1.1 lay).most)) ?_
    refine (?_ : Sat _ g₂ fun code g' => Does c code ready (post g')).mono
      fun code g' does => does.weaken fun s m ⟨hp, z⟩ => ⟨hp, (bound hp).mp z⟩
  all_goals
    first
    | refine arrayDynamic_does d a (by assumption) ih small start count tail b h t N fence buf use
        g₂ ready (Nat.le_trans vars le.vars) sr gr (readsStart.mono le₂.vars) readsCount
        (readsTail.mono le.vars)
        facts fail oom ?_
    | refine arrayStatic_does d a (by simp only [← Bool.not_eq_true]; assumption) small
        start count tail b h t N fence buf use g₂ ready sr gr (readsStart.mono le₂.vars) readsCount
        (readsTail.mono le.vars) facts fail oom ?_
  all_goals
    intro ws t' g₃ le₃ rw rt
    exact (cont ws t' g₃ (le.trans le₃) rw rt).mono fun k _ does =>
      does.weaken fun _ _ hp => ⟨hp.1.1.1.1.1.1, hp.2⟩

end Omegyu.Compile.Codec
