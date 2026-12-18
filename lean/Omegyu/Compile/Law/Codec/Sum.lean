import Omegyu.Compile.Law.Codec.SumCheck
import Omegyu.Compile.Law.Codec.Nested

/-!
# Sums

`componentLaw_sum`: `ComponentLaw` of a sum.  A dynamic one is the tuple of
its tag and its alternatives where its offset points (`nested_does`,
`MembersLaw`); `ownCheck` then reverts unless the tag is at most the last
index and the other alternatives are at their zeros (`ownCheck_dyn`), which
is when the values read are what a sum of that index spreads to
(`spread_iff`). Both the input and new allocations are above the guarded
cells, so `ownCheck` may safely load their byte string and array lengths.
A static sum is its words (`componentLaw_static`).

`lay_unique` applies to each alternative. The values
`MembersLaw` reads must be the only ones the data holds there, or the check
could reject them while other values pass it.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

theorem Leafwise.imp {R R' : Ty → U256 → Prop} (imp : ∀ σ w, R σ w → R' σ w) :
    (ls : List Ty) → (ws : List U256) → Leafwise R ls ws → Leafwise R' ls ws
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | σ :: ls, w :: ws, ⟨first, rest⟩ => ⟨imp σ w first, Leafwise.imp imp ls ws rest⟩

/-- A dynamic sum takes its tag, its alternatives' head and their tails. -/
theorem tailWords_sum {τs : List Ty} {ns : List String} {l : String}
    (dyn : Values.dynamic τs = true) (count : τs.length < 2 ^ 256) (v : (Ty.sum τs ns l).denote) :
    tailWords (.sum τs ns l) v = 1 + Values.headSize τs + tailsAll τs (Choice.spread τs v) := by
  simp only [tailWords, Ty.dynamic, dyn, ↓reduceIte, Ty.abi, List.length_append, length_heads,
    length_tails, Ty.tagWords_one count, Limbs.ofNat_one, List.length_singleton]

/-- The data holds one tuple at most at a place when it holds one value of
each member at most. -/
theorem layAll_unique {W : Nat → U256} {stop limit b : Nat} (fits : stop < 2 ^ 64)
    (few : limit < 2 ^ 256) :
    (τs : List Ty) → Values.small τs = true → (xs ys : Values τs) →
    (h t : Nat) → LayAll W stop limit b τs xs h t → LayAll W stop limit b τs ys h t → xs = ys
  | [], _, (), (), _, _, _, _ => rfl
  | τ :: τs, small, (x, xs), (y, ys), h, t, ⟨lx, rx⟩, ⟨ly, ry⟩ => by
    rw [Values.small_cons] at small
    have same := lay_unique τ small.1 W stop limit b h t x y fits few lx ly
    subst same
    rw [layAll_unique fits few τs small.2 xs ys _ _
      rx ry]

/-- A sum: a dynamic one is its tag and its alternatives, read from where
its offset points, one alternative named by the tag and the others at
their zeros; a static one its words. -/
theorem componentLaw_sum (τs : List Ty) (ns : List String) (l : String) (ih : MembersLaw τs) :
    ComponentLaw (.sum τs ns l) := by
  cases dyn : Values.dynamic τs
  case false => exact componentLaw_static _ (by simp [Ty.dynamic, dyn])
  intro c post d base head tail b h t fence buf use g pre vars small stable grows readsBase readsHead readsTail
    eval bad oom cont
  simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
  have heads := Values.headSize_le_size τs
  have nonempty : τs ≠ [] := by rintro rfl; simp [Values.dynamic] at dyn
  let H := Values.headSize τs
  have code : component d.source (.sum τs ns l) base head tail use = (do
      sumOnly τs
      nested d.source (1 + H) base head tail (fun inner use => d.source.word inner fun tag =>
        named tag fun tag => members d.source inner τs 32 (lit (32 * (1 + H))) fun ws ended =>
          ownCheck tag τs ws (use (tag :: ws) ended)) use) := by
    simp only [component, dyn, ↓reduceIte, H]
  rw [code]
  have lay (v : (Ty.sum τs ns l).denote) : Payload.Lays d b (.sum τs ns l) v h t ↔
      d.word (b + h) = BitVec.ofNat 256 t ∧
      d.word (b + t) = BitVec.ofNat 256 (Choice.index τs v) ∧
      Payload.LaysAll d (b + t) τs (Choice.spread τs v) 32 (32 * (1 + H)) := by
    simp only [Payload.Lays, Payload.LaysAll, Lay, dyn, ↓reduceIte, H]
  refine Sat.bind (sumOnly_sat (Ty.tagWords_one small.1.1) ?_)
  refine nested_does d (1 + H) base head tail b h t fence buf _ use g pre vars stable
    readsBase readsTail readsHead
    (by omega) (fun s m hp => ?_) (fun ex no => bad ex fun ⟨v, found⟩ => no ?_) ?_
  · obtain ⟨size, ready, atB, atH, atT, within, ends, _, safe⟩ := eval s m hp
    simp only [Ty.headSize, Ty.dynamic, dyn, ↓reduceIte] at within
    exact ⟨size, ready, atB, atH, atT, by omega, ends, safe⟩
  · obtain ⟨first, _, all⟩ := (lay v).mp found
    exact ⟨first, by have := layAll_tail τs _ _ _ all; omega⟩
  intro inner g₁ le₁ readsInner
  let pre₂ (s : Ir.Scope) (m : Ir.Machine) : Prop :=
    pre s m ∧ d.word (b + h) = BitVec.ofNat 256 t ∧
      inner.eval c s.vars = BitVec.ofNat 256 (b + t) ∧ b + t + 32 * (1 + H) ≤ d.stop
  have stable₂ : Stable g₁.nextVar pre₂ := fun s m v w le ⟨hp, first, atI, within⟩ =>
    ⟨stable.mono le₁.vars s m v w le hp, first, (Stable.eval readsInner _) s m v w le atI,
      within⟩
  refine d.namedWord_does inner (b + t) fence buf _ g₁ pre₂ (Nat.le_trans vars le₁.vars)
    stable₂ readsInner (fun s m hp => ?_) fun tag g₂ le₂ readsTag => ?_
  · obtain ⟨fits, ready, _, _, _, _, _, _, safe⟩ := eval s m hp.1
    have room := hp.2.2.2
    exact ⟨ready.later (by omega), fits, hp.2.2.1, by omega, safe⟩
  -- Alternatives may also point back into the input buffer.
  let pre₃ (s : Ir.Scope) (m : Ir.Machine) : Prop :=
    pre s m ∧
      d.word (b + h) = BitVec.ofNat 256 t ∧
      inner.eval c s.vars = BitVec.ofNat 256 (b + t) ∧ b + t + 32 * (1 + H) ≤ d.stop ∧
      tag.eval c s.vars = d.word (b + t)
  have readsInner₂ := readsInner.mono le₂.vars
  have stable₃ : Stable g₂.nextVar pre₃ :=
    fun s m v w le ⟨hp, first, atI, within, atTag⟩ =>
      ⟨stable.mono (le₁.trans le₂).vars s m v w le hp, first,
        (Stable.eval readsInner₂ _) s m v w le atI, within,
        (Stable.eval readsTag _) s m v w le atTag⟩
  have grows₃ : GrowStable pre₃ := fun s m m' ⟨hp, rest⟩ grown =>
    ⟨grows s m m' hp grown, rest⟩
  refine (ih d inner (lit (32 * (1 + H))) (b + t) 32 (32 * (1 + H)) fence buf _ g₂ pre₃
    (Nat.le_trans vars (le₁.trans le₂).vars) small.2 stable₃
    grows₃ readsInner₂ (Reads.lit _) (fun s m hp => ?_)
    (fun ⟨s, m, hp⟩ no => bad ⟨s, m, hp.1⟩ fun ⟨v, found⟩ =>
      no ⟨_, ((lay v).mp found).2.2⟩) oom ?_).mono fun code g' does =>
        does.weaken fun s m ⟨⟨hp, first, atI, within⟩, atTag⟩ => ?_
  · obtain ⟨size, ready, _, _, _, _, _, heap⟩ := eval s m hp.1
    exact ⟨size, ready.later (by omega), hp.2.2.1, rfl, by omega, by omega, heap⟩
  rotate_left
  · refine ⟨hp, first, atI, within, ?_⟩
    exact atTag
  intro ws ended g₃ le₃ readsWs readsEnded
  have readsTag₃ := readsTag.mono le₃.vars
  let found (s : Ir.Scope) (m : Ir.Machine) : Prop :=
    ∃ xs, Payload.LaysAll d (b + t) τs xs 32 (32 * (1 + H)) ∧
      ResidentAll buf fence m.memory m.heap τs xs (ws.map (·.eval c s.vars)) ∧
      b + t + 32 * (1 + H) + 32 * tailsAll τs xs ≤ d.stop ∧
      ended.eval c s.vars = BitVec.ofNat 256 (32 * (1 + H) + 32 * tailsAll τs xs)
  have stable₄ : Stable g₃.nextVar fun s m => pre₃ s m ∧ found s m :=
    Stable.and (stable₃.mono le₃.vars) fun s m v w le ⟨xs, all, leaves, ends, atE⟩ =>
      ⟨xs, all, by simp only; rw [readsWs.eval_set c s.vars le w]; exact leaves, ends,
        (Stable.eval readsEnded _) s m v w le atE⟩
  -- What `ownCheck` checks is that the values read are a sum's.
  have spread (s : Ir.Scope) (m : Ir.Machine) (xs : Values τs)
      (leaves : ResidentAll buf fence m.memory m.heap τs xs (ws.map (·.eval c s.vars))) :
      ((tag.eval c s.vars).toNat ≤ τs.length - 1 ∧ altsZero m.memory (tag.eval c s.vars).toNat 0
        τs (ws.map (·.eval c s.vars))) ↔
      ∃ v, Choice.index τs v = (tag.eval c s.vars).toNat ∧ Choice.spread τs v = xs := by
    rw [altsZero_iff 0 τs small.2 xs _ leaves.leaves]
    exact spread_iff τs nonempty _ xs
  have tagged (s : Ir.Scope) (m : Ir.Machine) (hp : pre₃ s m) (v : (Ty.sum τs ns l).denote) :
      d.word (b + t) = BitVec.ofNat 256 (Choice.index τs v) ↔
        Choice.index τs v = (tag.eval c s.vars).toNat := by
    rw [hp.2.2.2.2, eq_lit_iff _ _ (by have := Choice.index_le τs v; omega), eq_comm]
  refine ownCheck_dyn (pre := fun s m => pre₃ s m ∧ found s m) small.2 small.1.1 stable₄
    readsTag₃ readsWs (fun s m ⟨hp, xs, _, leaves, _⟩ => ?_)
    (fun ⟨s, m, ⟨hp, xs, all, leaves, _⟩, no⟩ => bad ⟨s, m, hp.1⟩ fun ⟨v, lv⟩ => no ?_) ?_
  · refine Leafwise.imp (fun σ w above ptr cl found => ?_) _ _
      (leavesAll_above τs small.2 xs _ leaves.leaves)
    have := (eval s m hp.1).2.2.2.2.2.2.2.2.clear cl found
    have := above ptr
    omega
  · obtain ⟨_, tagW, allV⟩ := (lay v).mp lv
    have same := layAll_unique (eval s m hp.1).1 (Payload.limit_lt (eval s m hp.1).1)
      τs small.2 _ _ _ _ all allV
    exact (spread s m xs leaves).mpr ⟨v, (tagged s m hp v).mp tagW, same.symm⟩
  intro g₄ le₄
  have stableOk : Stable g₄.nextVar fun s m => (tag.eval c s.vars).toNat ≤ τs.length - 1 ∧
      altsZero m.memory (tag.eval c s.vars).toNat 0 τs (ws.map (·.eval c s.vars)) := by
    intro s m v w le hp
    have ht := (Stable.eval (readsTag₃.mono le₄.vars) (tag.eval c s.vars)) s m v w le rfl
    have hw := (Stable.evals (c := c) (readsWs.mono le₄.vars) (ws.map (·.eval c s.vars)))
      s m v w le rfl
    simp only at ht hw ⊢
    rw [ht, hw]
    exact hp
  refine named_does ((stable₄.mono le₄.vars).and stableOk)
    (Reads.sum (readsTail.mono (le₁.trans (le₂.trans (le₃.trans le₄))).vars)
      (readsEnded.mono le₄.vars)) fun tail' g₅ le₅ readsT' => ?_
  refine (cont (tag :: ws) tail' g₅ (le₁.trans (le₂.trans (le₃.trans (le₄.trans le₅))))
    (Reads.cons.mpr ⟨readsTag₃.mono (le₄.trans le₅).vars, readsWs.mono (le₄.trans le₅).vars⟩)
    readsT').mono fun k g₆ does => does.weaken
      fun s m ⟨⟨⟨hp, xs, all, leaves, ends, atE⟩, ok⟩, atT'⟩ => ?_
  obtain ⟨v, idx, spr⟩ := (spread s m xs leaves).mp ok
  subst spr
  have tagW := (tagged s m hp v).mpr idx
  refine ⟨hp.1, v, (lay v).mpr ⟨hp.2.1, tagW, all⟩, ?_, ?_, ?_⟩
  · intro M agree
    refine ⟨⟨?_, small.1.1⟩, leaves M agree⟩
    simp only [List.map_cons, List.head?_cons, hp.2.2.2.2, tagW]
  · rw [tailWords_sum dyn small.1.1]
    omega
  · obtain ⟨_, _, _, _, atT, _⟩ := eval s m hp.1
    rw [atT', eval_sum, atT, atE, ← BitVec.ofNat_add, tailWords_sum dyn small.1.1]
    congr 1
    omega

end Omegyu.Compile.Codec
