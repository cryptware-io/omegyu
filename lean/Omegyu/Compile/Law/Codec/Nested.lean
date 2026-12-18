import Omegyu.Compile.Law.Codec.Members
import Omegyu.Compile.Law.Codec.ComponentBase
import Omegyu.Compile.Law.Codec.LayAbiLength

/-!
# Dynamic tuples

`nested_does`: the code `nested` makes reverts without data unless the
head word of a dynamic component is the offset where the tails so far end
and the component's own head lies within the data, and goes on with the
code of its body there.  `componentLaw_tuple`: `ComponentLaw` of a tuple,
its members read by `MembersLaw` from where its offset points; its head is
no longer than its words (`Values.headSize_le_size`), which `small` bounds,
so the check of where the head ends does not wrap.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- A dynamic tuple takes its head and its members' tails in the tail. -/
theorem tailWords_tuple {τs : List Ty} {ns : List String} (dyn : Values.dynamic τs = true)
    (xs : Values τs) :
    tailWords (.tuple τs ns) xs = Values.headSize τs + tailsAll τs xs := by
  simp only [tailWords, Ty.dynamic, dyn, ↓reduceIte, Ty.abi, List.length_append, length_heads,
    length_tails]

/-- A dynamic component's head word: it must be the offset `t` the tails so
far end at, and the component's own head of `heads` words must lie within
the data from there; the body then runs from there. -/
theorem nested_does {c : Ir.Context} (d : Payload c) {post : Lowering → Ir.Outcome → Prop} (heads : Nat)
    (base head tail : Ir.Expr) (b h t f : Nat) (buf : Buffer)
    (body : Ir.Expr → (List Ir.Expr → Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code)
    (use : List Ir.Expr → Ir.Expr → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop) (vars : d.vars ≤ g.nextVar)
    (stable : Stable g.nextVar pre)
    (readsBase : Sim.Reads g.nextVar [base]) (readsTail : Sim.Reads g.nextVar [tail])
    (readsHead : Sim.Reads g.nextVar [head]) (fits : 32 * heads < 2 ^ 192)
    (eval : ∀ s m, pre s m → d.stop < 2 ^ 64 ∧ d.Ready buf b s m ∧
      base.eval c s.vars = BitVec.ofNat 256 b ∧
      head.eval c s.vars = BitVec.ofNat 256 (b + h) ∧ tail.eval c s.vars = BitVec.ofNat 256 t ∧
      b + h + 32 ≤ d.stop ∧ b + t ≤ d.stop ∧ buf.Safe c f)
    (bad : (∃ s m, pre s m) → ¬ (d.word (b + h) = BitVec.ofNat 256 t ∧
      b + t + 32 * heads ≤ d.stop) → ∀ g', post g' (.reverted .empty))
    (inside : ∀ inner g₁, g.Le g₁ → Sim.Reads g₁.nextVar [inner] →
      Sat (body inner fun ws ended => named (sum tail ended) fun tail => use ws tail) g₁
        fun code g₂ => Does c code (fun s m => pre s m ∧
          d.word (b + h) = BitVec.ofNat 256 t ∧
          inner.eval c s.vars = BitVec.ofNat 256 (b + t) ∧
          b + t + 32 * heads ≤ d.stop) (post g₂)) :
    Sat (nested d.source heads base head tail body use) g fun code g' =>
      Does c code pre (post g') := by
  unfold nested
  refine d.offset_does head tail (b + h) t f buf _ g pre vars stable readsHead
    (fun s m hp => ?_) (fun ex no => bad ex fun ok => no ok.1) fun g₀ le₀ => ?_
  · obtain ⟨size, r, _, hh, ht, near, _, safe⟩ := eval s m hp
    exact ⟨r.later (by omega), size, hh, ht, near, safe⟩
  let pre₁ (s : Ir.Scope) (m : Ir.Machine) : Prop :=
    pre s m ∧ d.word (b + h) = BitVec.ofNat 256 t
  refine named_does (pre := pre₁) ((stable.mono le₀.vars).and (Stable.const _))
    (Reads.sum (readsBase.mono le₀.vars) (readsTail.mono le₀.vars)) fun inner g₁ step readsInner => ?_
  have le₁ := le₀.trans step
  have within (s : Ir.Scope) (m : Ir.Machine) (hp : pre s m)
      (at_ : inner.eval c s.vars = (sum base tail).eval c s.vars) :
      inner.eval c s.vars = BitVec.ofNat 256 (b + t) ∧
      ((Ir.Expr.bin .gt (plus inner (32 * heads)) d.source.stop).eval c s.vars = 0 ↔
        b + t + 32 * heads ≤ d.stop) := by
    obtain ⟨size, ready, atB, _, atT, _, ends, _⟩ := eval s m hp
    have atI : inner.eval c s.vars = BitVec.ofNat 256 (b + t) := by
      rw [at_, eval_sum, atB, atT, BitVec.ofNat_add]
    refine ⟨atI, ?_⟩
    rw [gt_eval, eval_plus, atI, ← BitVec.ofNat_add, ready.stopEval, toNat_lit (by omega),
      toNat_lit (by omega)]
  refine check_sat (fun ⟨s, m, ⟨⟨hp, _⟩, at_⟩, cond⟩ => bad ⟨s, m, hp⟩ fun ⟨_, ends⟩ =>
    cond ((within s m hp at_).2.mpr ends)) ?_
  exact (inside inner g₁ le₁ readsInner).mono fun code g₂ does =>
    does.weaken fun s m ⟨⟨⟨hp, first⟩, at_⟩, cond⟩ =>
      ⟨hp, first, (within s m hp at_).1, (within s m hp at_).2.mp cond⟩

/-- The tails of a tuple laid out start within the data. -/
theorem layAll_tail {W : Nat → U256} {stop limit b : Nat} : (τs : List Ty) → (xs : Values τs) →
    (h t : Nat) → LayAll W stop limit b τs xs h t → b + t ≤ stop
  | [], _, _, _, lay => lay
  | τ :: τs, (x, xs), h, t, lay => by
    have := layAll_tail τs xs _ _ lay.2
    omega

/-- A tuple: a dynamic one is its members, read from where its offset
points; a static one its words. -/
theorem componentLaw_tuple (τs : List Ty) (ns : List String) (ih : MembersLaw τs) :
    ComponentLaw (.tuple τs ns) := by
  cases dyn : Values.dynamic τs
  case false => exact componentLaw_static _ (by simp [Ty.dynamic, dyn])
  intro c post d base head tail b h t fence buf use g pre vars small stable grows readsBase readsHead readsTail
    eval bad oom cont
  simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
  have heads := Values.headSize_le_size τs
  let H := Values.headSize τs
  have code : component d.source (.tuple τs ns) base head tail use = nested d.source H base head
      tail (fun inner => members d.source inner τs 0 (lit (32 * H))) use := by
    simp only [component, dyn, ↓reduceIte, H]
  rw [code]
  have lay (x : Values τs) : Payload.Lays d b (.tuple τs ns) x h t ↔
      d.word (b + h) = BitVec.ofNat 256 t ∧ Payload.LaysAll d (b + t) τs x 0 (32 * H) := by
    simp only [Payload.Lays, Payload.LaysAll, Lay, dyn, ↓reduceIte, H]
  refine nested_does d H base head tail b h t fence buf _ use g pre vars stable
    readsBase readsTail readsHead (by omega)
    (fun s m hp => ?_) (fun ex no => bad ex fun ⟨x, found⟩ => no ?_) ?_
  · obtain ⟨size, ready, atB, atH, atT, within, ends, _, safe⟩ := eval s m hp
    simp only [Ty.headSize, Ty.dynamic, dyn, ↓reduceIte] at within
    exact ⟨size, ready, atB, atH, atT, by omega, ends, safe⟩
  · obtain ⟨first, all⟩ := (lay x).mp found
    exact ⟨first, by have := layAll_tail τs x _ _ all; omega⟩
  intro inner g₁ le₁ readsInner
  let pre₂ (s : Ir.Scope) (m : Ir.Machine) : Prop :=
    pre s m ∧ d.word (b + h) = BitVec.ofNat 256 t ∧
      inner.eval c s.vars = BitVec.ofNat 256 (b + t) ∧ b + t + 32 * H ≤ d.stop
  have stable₂ : Stable g₁.nextVar pre₂ := fun s m v w le ⟨hp, first, atI, within⟩ =>
    ⟨stable.mono le₁.vars s m v w le hp, first, (Stable.eval readsInner _) s m v w le atI,
      within⟩
  refine ih d inner (lit (32 * H)) (b + t) 0 (32 * H) fence buf _ g₁ pre₂
    (Nat.le_trans vars le₁.vars) small.2 stable₂
    (fun s m m' ⟨hp, rest⟩ grown => ⟨grows s m m' hp grown, rest⟩) readsInner (Reads.lit _)
    (fun s m hp => ?_) (fun ⟨s, m, hp⟩ no => bad ⟨s, m, hp.1⟩ fun ⟨x, found⟩ =>
      no ⟨x, ((lay x).mp found).2⟩) oom ?_
  · obtain ⟨size, ready, _, _, _, _, _, heap⟩ := eval s m hp.1
    exact ⟨size, ready.later (by omega), hp.2.2.1, rfl, by omega, by omega, heap⟩
  intro ws ended g₂ le₂ readsWs readsEnded
  refine named_does (Stable.and (stable₂.mono le₂.vars) fun s m v w le ⟨xs, all, leaves, ends,
    atE⟩ => ⟨xs, all, by rw [readsWs.eval_set c s.vars le w]; exact leaves, ends,
      (Stable.eval readsEnded _) s m v w le atE⟩)
    (Reads.sum (readsTail.mono (le₁.trans le₂).vars) readsEnded) ?_
  intro tail' g₃ le₃ readsT'
  refine (cont ws tail' g₃ (le₁.trans (le₂.trans le₃)) (readsWs.mono le₃.vars) readsT').mono
    fun k g₄ does => does.weaken fun s m ⟨⟨⟨hp, first, _, _⟩, xs, all, leaves, ends, atE⟩, atT'⟩ =>
      ⟨hp, xs, (lay xs).mpr ⟨first, all⟩, fun M h => leaves M h, ?_, ?_⟩
  · rw [tailWords_tuple dyn]; omega
  · obtain ⟨_, _, _, _, atT, _⟩ := eval s m hp
    rw [atT', eval_sum, atT, atE, ← BitVec.ofNat_add, tailWords_tuple dyn]
    congr 1
    omega

end Omegyu.Compile.Codec
