import Omegyu.Compile.Law.Codec.PutMembers
import Omegyu.Compile.Law.Codec.LayAbiLength

/-!
# Writing dynamic tuples and sums

`nestedOut_does`: `nestedOut` stores the offset `T` in the head, then has
its body write an encoding at `B + T` (heads, then tails, `Puts`), and
gives where the outer tails then end.  `putLaw_tuple`: a dynamic tuple's
body writes its components (`membersPutLaw`) from `B + T`.  `putLaw_sum`:
a dynamic sum's body stores its tag at `B + T`, then writes every
alternative, the one it holds and zeros, from the word after.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- Storing words from an address. -/
theorem does_storeAt {c : Ir.Context} {rest : Ir.Code} {pre : Ir.Scope → Ir.Machine → Prop}
    {post : Ir.Outcome → Prop} (ws : List Ir.Expr) (a : Ir.Expr) (A : Nat)
    (eval : ∀ s m, pre s m → (a.eval c s.vars).toNat = A ∧
      (∀ g, c.cells = some g → g.hi ≤ A) ∧ A + 32 * ws.length < 2 ^ 256)
    (k : Does c rest (fun s m => ∃ m₀, pre s m₀ ∧
      m = { m₀ with memory := storedAt m₀.memory A (ws.map (·.eval c s.vars)) }) post) :
    Does c (storeAt a ws rest) pre post := by
  intro s m hp
  obtain ⟨at_, clear, fits⟩ := eval s m hp
  rw [run_storeAt c s rest ws a m A clear at_ fits]
  exact k s _ ⟨m, hp, rfl⟩

/-- A nested encoding: the offset `T` stored at `B + h`, then the body's
heads and tails from `B + T`, and the outer tails end past them. -/
theorem nestedOut_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop}
    (base head tail : Ir.Expr) (body : Ir.Expr → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code)
    (use : Ir.Expr → LowerM Ir.Code) (B h T Hw : Nat) (heads tails : List U256) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop) (stable : Stable g.nextVar pre)
    (readsBase : Sim.Reads g.nextVar [base]) (readsTail : Sim.Reads g.nextVar [tail])
    (len : heads.length = Hw)
    (eval : ∀ s m, pre s m → base.eval c s.vars = BitVec.ofNat 256 B ∧
      head.eval c s.vars = BitVec.ofNat 256 (B + h) ∧ tail.eval c s.vars = BitVec.ofNat 256 T ∧
      (∀ g, c.cells = some g → g.hi ≤ B + h) ∧ h + 32 ≤ T ∧
      B + T + 32 * (Hw + tails.length) < 2 ^ 256)
    (inside : ∀ inner g₁ (pre₁ : Ir.Scope → Ir.Machine → Prop) (k : Ir.Expr → LowerM Ir.Code),
      g.Le g₁ → Sim.Reads g₁.nextVar [inner] → Stable g₁.nextVar pre₁ →
      (∀ s m, pre₁ s m → ∃ m₀, pre s m₀ ∧
        m = { m₀ with memory := m₀.memory.storeWord (B + h) (BitVec.ofNat 256 T) } ∧
        inner.eval c s.vars = BitVec.ofNat 256 (B + T)) →
      (∀ ended g₂, g₁.Le g₂ → Sim.Reads g₂.nextVar [ended] →
        Sat (k ended) g₂ fun code g₃ =>
          Does c code (Puts c pre₁ (B + T) 0 Hw heads tails ended) (post g₃)) →
      Sat (body inner k) g₁ fun code g' => Does c code pre₁ (post g'))
    (cont : ∀ t' g₁, g.Le g₁ → Sim.Reads g₁.nextVar [t'] →
      Sat (use t') g₁ fun k g₂ => Does c k (fun s m => ∃ m₀, pre s m₀ ∧
        Wrote m₀ m (Spans B h T 1 (Hw + tails.length)) ∧
        wordsAt m.memory (B + h) 1 = [BitVec.ofNat 256 T] ∧
        wordsAt m.memory (B + T) (Hw + tails.length) = heads ++ tails ∧
        t'.eval c s.vars = BitVec.ofNat 256 (T + 32 * (Hw + tails.length))) (post g₂)) :
    Sat (nestedOut base head tail body use) g fun code g' => Does c code pre (post g') := by
  let stored (m₀ : Ir.Machine) : Ir.Machine :=
    { m₀ with memory := m₀.memory.storeWord (B + h) (BitVec.ofNat 256 T) }
  let pre₁ (s : Ir.Scope) (m : Ir.Machine) : Prop := ∃ m₀, pre s m₀ ∧ m = stored m₀
  have stable₁ : Stable g.nextVar pre₁ := fun s m u w lu ⟨m₀, hp, same⟩ =>
    ⟨m₀, stable s m₀ u w lu hp, same⟩
  have readsStart : Sim.Reads g.nextVar [sum base tail] := Reads.sum readsBase readsTail
  unfold nestedOut
  refine Sat.bind (Sat.mono (Q := fun code g' => Does c code pre₁ (post g'))
    (fun inner g' does => Sat.pure' ?_) ?_)
  rotate_left
  · refine named_does stable₁ readsStart fun inner g₁ le₁ readsInner => ?_
    let pre₂ (s : Ir.Scope) (m : Ir.Machine) : Prop :=
      pre₁ s m ∧ inner.eval c s.vars = (sum base tail).eval c s.vars
    have stable₂ : Stable g₁.nextVar pre₂ := by
      rintro s m u w lu ⟨h₁, same⟩
      refine ⟨stable₁ s m u w (Nat.le_trans le₁.vars lu) h₁, ?_⟩
      rw [eval_set_one readsInner c s.vars lu w,
        eval_set_one (readsStart.mono le₁.vars) c s.vars lu w]
      exact same
    have facts : ∀ s m, pre₂ s m → ∃ m₀, pre s m₀ ∧ m = stored m₀ ∧
        inner.eval c s.vars = BitVec.ofNat 256 (B + T) := by
      rintro s m ⟨⟨m₀, hp, rfl⟩, at_⟩
      obtain ⟨atBase, _, atTail, _⟩ := eval s m₀ hp
      exact ⟨m₀, hp, rfl, by rw [at_, eval_sum, atBase, atTail, BitVec.ofNat_add]⟩
    refine inside inner g₁ pre₂ _ le₁ readsInner stable₂ facts
      fun ended g₂ le₂ readsEnded => ?_
    refine named_does (Puts.stable (stable₂.mono le₂.vars) readsEnded)
      (Reads.sum (readsTail.mono (le₁.trans le₂).vars) readsEnded)
      fun t' g₃ le₃ readsT => ?_
    refine (cont t' g₃ ((le₁.trans le₂).trans le₃) readsT).mono fun k g₄ does =>
      does.weaken fun s m ⟨puts, at_⟩ => ?_
    obtain ⟨m₁, ⟨⟨m₀, hp, rfl⟩, _⟩, wrote, first, rest, atEnded⟩ := puts
    obtain ⟨_, _, atTail, _, before, _⟩ := eval s m₀ hp
    rw [len, Nat.add_zero] at first
    unfold Spans Within at wrote
    refine ⟨m₀, hp, (Wrote.storeWord m₀ (B + h) _).trans wrote
      (fun i r => .inl (by unfold Within at r ⊢; omega))
      (fun i r => .inr (by unfold Within; omega)), ?_, ?_, ?_⟩
    · rw [wordsAt_wrote wrote fun i lo hi r => by omega]
      exact wordsAt_storeWord _ _ _
    · rw [wordsAt_append, first, rest]
    · rw [at_, eval_sum, atTail, atEnded, ← BitVec.ofNat_add]
      congr 1
      omega
  · refine does_mstore (B + h) (BitVec.ofNat 256 T) (fun s m hp => ?_) does
    obtain ⟨_, atHead, atTail, clear, before, fits⟩ := eval s m hp
    exact ⟨by rw [atHead, toNat_ofNat_lt (by omega)], atTail, clear⟩

/-- Writing a dynamic component as a nested encoding meets `Put` when the
encoding is its own: one head word, `heads ++ tails` its tail. -/
theorem put_of_nested {c : Ir.Context} {pre : Ir.Scope → Ir.Machine → Prop} {τ : Ty}
    {x : τ.denote} {B h T Hw : Nat} {heads tails : List U256} {t' : Ir.Expr} {s : Ir.Scope}
    {m : Ir.Machine} (dyn : τ.dynamic = true) (abi : τ.abi x = heads ++ tails)
    (len : heads.length = Hw)
    (nested : ∃ m₀, pre s m₀ ∧ Wrote m₀ m (Spans B h T 1 (Hw + tails.length)) ∧
      wordsAt m.memory (B + h) 1 = [BitVec.ofNat 256 T] ∧
      wordsAt m.memory (B + T) (Hw + tails.length) = heads ++ tails ∧
      t'.eval c s.vars = BitVec.ofNat 256 (T + 32 * (Hw + tails.length))) :
    Put c pre τ x B h T t' s m := by
  have hs : τ.headSize = 1 := by simp [Ty.headSize, dyn]
  have tw : tailWords τ x = Hw + tails.length := by
    rw [tailWords_dynamic dyn, abi, List.length_append, len]
  obtain ⟨m₀, hp, wrote, first, rest, at_⟩ := nested
  refine ⟨m₀, hp, ?_, ?_, ?_, ?_⟩
  · rw [hs, tw]
    exact wrote
  · rw [hs, first]
    simp [headOf, dyn]
  · rw [tw, rest]
    simp [tailOf, dyn, abi]
  · rw [tw]
    exact at_

theorem small_tuple {τs : List Ty} {ns : List String} (small : (Ty.tuple τs ns).small = true) :
    Values.small τs = true := by
  simp only [Ty.small, Bool.and_eq_true] at small
  exact small.2

/-- A dynamic tuple: its offset in the head, its components from where it
starts. -/
theorem putLaw_tuple {τs : List Ty} {ns : List String} (dyn : Values.dynamic τs = true)
    (members : MembersPutLaw τs) : PutLaw (.tuple τs ns) := by
  intro c post ws base head tail x ls B h T lo use g pre small stable readsWs readsBase _
    readsTail eval cont
  have dyn' : (Ty.tuple τs ns).dynamic = true := dyn
  have hs : (Ty.tuple τs ns).headSize = 1 := by simp [Ty.headSize, dyn']
  have tw : tailWords (.tuple τs ns) x = Values.headSize τs + (Values.tails τs x).length := by
    rw [tailWords_dynamic dyn']
    simp [Ty.abi, length_heads]
  simp only [put, dyn, ↓reduceIte]
  refine nestedOut_does base head tail _ use B h T (Values.headSize τs)
    (Values.heads τs x (Values.headSize τs)) (Values.tails τs x) g pre stable readsBase readsTail
    (length_heads _ _ _) (fun s m hp => ?_)
    (fun inner g₁ pre₁ k le₁ readsInner stable₁ facts law => ?_)
    fun t' g₁ le₁ readsT => (cont t' g₁ le₁ readsT).mono fun k g₂ does =>
      does.weaken fun s m nested => put_of_nested dyn' rfl (length_heads _ _ _) nested
  · obtain ⟨atBase, atHead, atTail, _, _, clear, low, _, above, before, fits⟩ := eval s m hp
    rw [hs] at before
    rw [tw] at fits
    exact ⟨atBase, atHead, atTail, fun g found => by have := clear g found; omega, before, fits⟩
  · refine members ws inner (lit (32 * Values.headSize τs)) x ls (B + T) 0
      (Values.headSize τs) lo k g₁ pre₁ (small_tuple small) stable₁ (readsWs.mono le₁.vars)
      readsInner (Reads.lit _) (fun s m h₁ => ?_) law
    obtain ⟨m₀, hp, rfl, atInner⟩ := facts s m h₁
    obtain ⟨_, _, _, evals, leaves, clear, low, high, above, before, fits⟩ := eval s m₀ hp
    rw [hs] at before
    rw [tw] at fits
    refine ⟨atInner, eval_lit _ _ _, evals,
      LeavesAll.wrote (Wrote.storeWord m₀ (B + h) _) (fun i r => by unfold Within at r; omega)
        high leaves, clear, low, high, by simp only; omega, by omega, by omega⟩

theorem small_sum {τs : List Ty} {ns : List String} {l : String}
    (small : (Ty.sum τs ns l).small = true) :
    τs.length < 2 ^ 256 ∧ Values.small τs = true := by
  simp only [Ty.small, Bool.and_eq_true, decide_eq_true_eq] at small
  exact ⟨small.1.1, small.2⟩

/-- A dynamic sum: its offset in the head, its tag where it starts, then
every alternative, the one it holds and zeros, from the word after. -/
theorem putLaw_sum {τs : List Ty} {ns : List String} {l : String}
    (dyn : Values.dynamic τs = true) (members : MembersPutLaw τs) :
    PutLaw (.sum τs ns l) := by
  intro c post ws base head tail x ls B h T lo use g pre small stable readsWs readsBase _
    readsTail eval cont
  obtain ⟨few, smallAll⟩ := small_sum small
  have dyn' : (Ty.sum τs ns l).dynamic = true := dyn
  have hs : (Ty.sum τs ns l).headSize = 1 := by simp [Ty.headSize, dyn']
  obtain ⟨H, isH⟩ : ∃ H, Values.headSize τs = H := ⟨_, rfl⟩
  let tag := BitVec.ofNat 256 (Choice.index τs x)
  let spread := Choice.spread τs x
  have abi : (Ty.sum τs ns l).abi x =
      [tag] ++ Values.heads τs spread (1 + H) ++ Values.tails τs spread := by
    simp only [Ty.abi, tagWords_one few, Limbs.ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      isH]
    rfl
  have len : ([tag] ++ Values.heads τs spread (1 + H)).length = 1 + H := by
    rw [List.length_append, length_heads, isH]
    rfl
  have tw : tailWords (.sum τs ns l) x = 1 + H + (Values.tails τs spread).length := by
    rw [tailWords_dynamic dyn', abi, List.length_append, len]
  simp only [put, dyn, ↓reduceIte, isH]
  refine nestedOut_does base head tail _ use B h T (1 + H)
    ([tag] ++ Values.heads τs spread (1 + H)) (Values.tails τs spread) g pre stable readsBase
    readsTail len (fun s m hp => ?_)
    (fun inner g₁ pre₁ k le₁ readsInner stable₁ facts law => ?_)
    fun t' g₁ le₁ readsT => (cont t' g₁ le₁ readsT).mono fun k g₂ does =>
      does.weaken fun s m nested => put_of_nested dyn' abi len nested
  · obtain ⟨atBase, atHead, atTail, _, _, clear, low, _, above, before, fits⟩ := eval s m hp
    rw [hs] at before
    rw [tw] at fits
    exact ⟨atBase, atHead, atTail, fun g found => by have := clear g found; omega, before, fits⟩
  · -- The tag, as the head of a writer with no tail, then the alternatives.
    let tagged : Ir.Scope → Ir.Machine → Prop :=
      Puts c pre₁ (B + T) 0 (1 + H) [tag] [] (lit (32 * (1 + H)))
    refine Sat.bind (Sat.mono (Q := fun code g' => Does c code tagged (post g'))
      (fun rest g' does => Sat.pure' ?_) ?_)
    rotate_left
    · refine members (ws.drop 1) inner (lit (32 * (1 + H))) spread (ls.drop 1) (B + T) 32
        (1 + H) lo _ g₁ tagged smallAll (Puts.stable stable₁ (Reads.lit _))
        (Reads.drop (readsWs.mono le₁.vars) 1) readsInner (Reads.lit _)
        (fun s m put => ?_) fun ended g₂ le₂ readsEnded => (law ended g₂ le₂ readsEnded).mono
          fun code g₃ does => does.weaken fun s m both => Puts.then (by
            rw [List.length_singleton, length_heads, isH]; omega) both
      obtain ⟨m₁, h₁, wrote, _, _, _⟩ := put
      have ⟨m₀, hp, same₁, atInner⟩ := facts s m₁ h₁
      subst same₁
      obtain ⟨_, _, _, evals, leaves, clear, low, high, above, before, fits⟩ := eval s m₀ hp
      rw [hs] at before
      rw [tw] at fits
      obtain ⟨_, leaves⟩ := leaves
      rw [← List.drop_one] at leaves
      have heap : m.heap = m₀.heap := by rw [wrote.rest]
      unfold Spans Within at wrote
      refine ⟨atInner, eval_lit _ _ _, by rw [List.map_drop, evals], ?_, clear,
        by omega, by omega, by omega, by rw [isH]; omega, by omega⟩
      exact LeavesAll.wrote wrote (fun i r => show m₀.heap ≤ i by omega) high
        (LeavesAll.wrote (Wrote.storeWord m₀ (B + h) _)
          (fun i r => by unfold Within at r; omega) high leaves)
    · refine does_storeAt (ws.take 1) inner (B + T) (fun s m h₁ => ?_)
        (does.weaken fun s m ⟨m₁, h₁, same⟩ => ?_)
      · obtain ⟨m₀, hp, rfl, atInner⟩ := facts s m h₁
        obtain ⟨_, _, _, _, _, clear, low, high, above, before, fits⟩ := eval s m₀ hp
        rw [tw] at fits
        refine ⟨by rw [atInner, toNat_ofNat_lt (by omega)],
          fun g found => by have := clear g found; omega, ?_⟩
        have : (ws.take 1).length ≤ 1 := by
          rw [List.length_take]
          exact Nat.min_le_left _ _
        omega
      · have ⟨m₀, hp, _, _⟩ := facts s m₁ h₁
        obtain ⟨_, _, _, evals, leaves, _⟩ := eval s m₀ hp
        obtain ⟨⟨first, _⟩, _⟩ := leaves
        have tagWord : (ws.take 1).map (·.eval c s.vars) = [tag] := by
          rw [List.map_take, evals]
          cases ls with
          | nil => cases first
          | cons w ls =>
            simp only [List.head?_cons, Option.some.injEq] at first
            simp [first, tag]
        rw [tagWord] at same
        subst same
        refine ⟨m₁, h₁, ?_, ?_, rfl, by simp⟩
        · exact (Wrote.storedAt m₁ (B + T) [tag]).mono fun i r => .inl (by
            unfold Within at r ⊢; omega)
        · simp only [storedAt, List.length_singleton, Nat.add_zero]
          exact wordsAt_storeWord _ _ _

end Omegyu.Compile.Codec
