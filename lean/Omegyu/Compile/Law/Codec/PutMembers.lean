import Omegyu.Compile.Law.Codec.PutLeaf
import Omegyu.Compile.Law.Codec.LayAbiLength

/-!
# Writing the components of a tuple in turn

`Puts c pre B h Tw heads tails t'`: the machine is one where `pre` held,
with `heads` written from `B + h`, `tails` from `B + 32 * Tw` and nothing
else, and `t'` is where the tails then end.  One component's writer ends
so (`put_puts`), and one writer after another ends so with both heads and
both tails (`Puts.then`).  `membersPutLaw`: the code `putMembers` makes
writes the head of a tuple's components from `B + h` and their tails from
`B + 32 * Tw` (`Values.heads`, `Values.tails`).
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

theorem wordsAt_append (M : Ir.Memory) (p n k : Nat) :
    wordsAt M p (n + k) = wordsAt M p n ++ wordsAt M (p + 32 * n) k :=
  wordsFrom_add (M.loadWord) p n k

@[simp] theorem wordsAt_zero (M : Ir.Memory) (p : Nat) : wordsAt M p 0 = [] := rfl

/-- What a writer of components ends with: the machine is one where `pre`
held, with `heads` written from `B + h`, `tails` from `B + 32 * Tw` and
nothing else, and `t'` is where the tails then end. -/
def Puts (c : Ir.Context) (pre : Ir.Scope → Ir.Machine → Prop) (B h Tw : Nat)
    (heads tails : List U256) (t' : Ir.Expr) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  ∃ m₀, pre s m₀ ∧ Wrote m₀ m (Spans B h (32 * Tw) heads.length tails.length) ∧
    wordsAt m.memory (B + h) heads.length = heads ∧
    wordsAt m.memory (B + 32 * Tw) tails.length = tails ∧
    t'.eval c s.vars = BitVec.ofNat 256 (32 * Tw + 32 * tails.length)

theorem Puts.stable {c : Ir.Context} {pre : Ir.Scope → Ir.Machine → Prop} {n B h Tw : Nat}
    {heads tails : List U256} {t' : Ir.Expr} (stable : Stable n pre) (reads : Sim.Reads n [t']) :
    Stable n (Puts c pre B h Tw heads tails t') := by
  rintro s m v w le ⟨m₀, hp, rest⟩
  refine ⟨m₀, stable s m₀ v w le hp, rest.1, rest.2.1, rest.2.2.1, ?_⟩
  rw [eval_set_one reads c s.vars le w]
  exact rest.2.2.2

/-- Nothing written. -/
theorem Puts.none {c : Ir.Context} {pre : Ir.Scope → Ir.Machine → Prop} {B h Tw : Nat}
    {t' : Ir.Expr} {s : Ir.Scope} {m : Ir.Machine} (hp : pre s m)
    (at_ : t'.eval c s.vars = BitVec.ofNat 256 (32 * Tw)) : Puts c pre B h Tw [] [] t' s m :=
  ⟨m, hp, Wrote.refl m _, rfl, rfl, by simpa using at_⟩

/-- A writer after another: both heads, one after the other, and both
tails. -/
theorem Puts.then {c : Ir.Context} {pre : Ir.Scope → Ir.Machine → Prop} {B h Tw : Nat}
    {heads₁ tails₁ heads₂ tails₂ : List U256} {t' t'' : Ir.Expr} {s : Ir.Scope} {m : Ir.Machine}
    (apart : h + 32 * (heads₁.length + heads₂.length) ≤ 32 * Tw)
    (both : Puts c (Puts c pre B h Tw heads₁ tails₁ t') B (h + 32 * heads₁.length)
      (Tw + tails₁.length) heads₂ tails₂ t'' s m) :
    Puts c pre B h Tw (heads₁ ++ heads₂) (tails₁ ++ tails₂) t'' s m := by
  obtain ⟨m₁, ⟨m₀, hp, w₁, hd₁, tl₁, _⟩, w₂, hd₂, tl₂, at_⟩ := both
  unfold Spans Within at w₁ w₂
  refine ⟨m₀, hp, ?_, ?_, ?_, ?_⟩
  · refine w₁.trans w₂ (fun i r => ?_) (fun i r => ?_) <;> unfold Spans Within <;>
      simp only [List.length_append] <;> omega
  · rw [List.length_append, wordsAt_append, wordsAt_wrote w₂ fun i lo hi r => by omega, hd₁,
      Nat.add_assoc, hd₂]
  · rw [List.length_append, wordsAt_append, wordsAt_wrote w₂ fun i lo hi r => by omega, tl₁,
      show B + 32 * Tw + 32 * tails₁.length = B + 32 * (Tw + tails₁.length) by omega, tl₂]
  · rw [at_, List.length_append]
    congr 1
    omega

theorem Put.stable {c : Ir.Context} {pre : Ir.Scope → Ir.Machine → Prop} {n : Nat} {τ : Ty}
    {x : τ.denote} {B h T : Nat} {t' : Ir.Expr} (stable : Stable n pre)
    (reads : Sim.Reads n [t']) : Stable n (Put c pre τ x B h T t') := by
  rintro s m v w le ⟨m₀, hp, rest⟩
  refine ⟨m₀, stable s m₀ v w le hp, rest.1, rest.2.1, rest.2.2.1, ?_⟩
  rw [eval_set_one reads c s.vars le w]
  exact rest.2.2.2

theorem length_headOf {τ : Ty} (x : τ.denote) (T : Nat) : (headOf τ x T).length = τ.headSize := by
  unfold headOf Ty.headSize
  split
  · rfl
  · next static => exact Ty.length_encode τ x (by simpa using static)

/-- One component's writer ends with its head and its tail written. -/
theorem put_puts {c : Ir.Context} {pre : Ir.Scope → Ir.Machine → Prop} {τ : Ty} {x : τ.denote}
    {B h Tw : Nat} {t' : Ir.Expr} {s : Ir.Scope} {m : Ir.Machine}
    (put : Put c pre τ x B h (32 * Tw) t' s m) :
    Puts c pre B h Tw (headOf τ x (32 * Tw)) (tailOf τ x) t' s m := by
  rw [Puts, length_headOf, length_tailOf]
  exact put

/-- The head of a tuple: the first component's, then the others'. -/
theorem heads_cons (τ : Ty) (τs : List Ty) (x : τ.denote) (xs : Values τs) (Tw : Nat) :
    Values.heads (τ :: τs) (x, xs) Tw =
      headOf τ x (32 * Tw) ++ Values.heads τs xs (Tw + tailWords τ x) := by
  simp only [Values.heads, headOf, tailWords]
  split
  · rfl
  · next static =>
    rw [Ty.abi_of_static τ x (by simpa using static), Nat.add_zero]

theorem tails_cons (τ : Ty) (τs : List Ty) (x : τ.denote) (xs : Values τs) :
    Values.tails (τ :: τs) (x, xs) = tailOf τ x ++ Values.tails τs xs := by
  simp only [Values.tails, tailOf]
  split <;> rfl

theorem LeavesAll.wrote {m₀ m : Ir.Machine} {R : Nat → Prop} {lo : Nat} {τs : List Ty}
    {xs : Values τs} {ls : List U256} (w : Wrote m₀ m R) (above : ∀ i, R i → m₀.heap ≤ i)
    (high : m₀.heap < 2 ^ 64) (leaves : LeavesAll m₀.memory lo m₀.heap τs xs ls) :
    LeavesAll m.memory lo m.heap τs xs ls := by
  have heap : m.heap = m₀.heap := by rw [w.rest]
  rw [heap]
  exact LeavesAll.grow (fun i _ lt => (w.keep i fun r => absurd (above i r) (by omega)).symm)
    (Nat.le_refl _) high τs xs ls leaves

/-- What the writer of a tuple's components needs where it starts. -/
def MembersPre (c : Ir.Context) (ws : List Ir.Expr) (base tail : Ir.Expr) (τs : List Ty)
    (xs : Values τs) (ls : List U256) (B h Tw lo : Nat) (s : Ir.Scope) (m : Ir.Machine) :
    Prop :=
  base.eval c s.vars = BitVec.ofNat 256 B ∧ tail.eval c s.vars = BitVec.ofNat 256 (32 * Tw) ∧
    ws.map (·.eval c s.vars) = ls ∧ LeavesAll m.memory lo m.heap τs xs ls ∧
    (∀ g, c.cells = some g → g.hi ≤ lo) ∧ lo ≤ m.heap ∧ m.heap < 2 ^ 64 ∧ m.heap ≤ B ∧
    h + 32 * Values.headSize τs ≤ 32 * Tw ∧
    B + 32 * Tw + 32 * (Values.tails τs xs).length < 2 ^ 256

/-- The law of the code writing a tuple's components. -/
def MembersPutLaw (τs : List Ty) : Prop :=
  ∀ {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} (ws : List Ir.Expr)
    (base tail : Ir.Expr) (xs : Values τs) (ls : List U256) (B h Tw lo : Nat)
    (use : Ir.Expr → LowerM Ir.Code) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop),
    Values.small τs = true → Stable g.nextVar pre → Sim.Reads g.nextVar ws →
    Sim.Reads g.nextVar [base] → Sim.Reads g.nextVar [tail] →
    (∀ s m, pre s m → MembersPre c ws base tail τs xs ls B h Tw lo s m) →
    (∀ t' g₁, g.Le g₁ → Sim.Reads g₁.nextVar [t'] →
      Sat (use t') g₁ fun k g₂ => Does c k
        (Puts c pre B h Tw (Values.heads τs xs Tw) (Values.tails τs xs) t') (post g₂)) →
    Sat (putMembers τs ws base h tail use) g fun code g' => Does c code pre (post g')

theorem membersPutLaw_nil : MembersPutLaw [] := by
  intro c post ws base tail xs ls B h Tw lo use g pre _ _ _ _ readsTail eval cont
  simp only [putMembers]
  exact (cont tail g (.refl g) readsTail).mono fun k g₂ does => does.weaken fun s m hp =>
    Puts.none hp (eval s m hp).2.1

theorem Reads.take {n : Nat} {ws : List Ir.Expr} (reads : Sim.Reads n ws) (k : Nat) :
    Sim.Reads n (ws.take k) := fun e mem => reads e (List.mem_of_mem_take mem)

theorem Reads.drop {n : Nat} {ws : List Ir.Expr} (reads : Sim.Reads n ws) (k : Nat) :
    Sim.Reads n (ws.drop k) := fun e mem => reads e (List.mem_of_mem_drop mem)

/-- A tuple's components, one writer after another. -/
theorem membersPutLaw_cons {τ : Ty} {τs : List Ty} (first : PutLaw τ) (rest : MembersPutLaw τs) :
    MembersPutLaw (τ :: τs) := by
  intro c post ws base tail xs ls B h Tw lo use g pre small stable readsWs readsBase readsTail
    eval cont
  obtain ⟨x, xs⟩ := xs
  obtain ⟨smallFirst, smallRest⟩ := Values.small_cons.mp small
  simp only [putMembers]
  refine first (ws.take τ.size) base (plus base h) tail x (ls.take τ.size) B h (32 * Tw) lo _ g
    pre smallFirst stable (Reads.take readsWs _) readsBase (Reads.plus readsBase h) readsTail
    (fun s m hp => ?_) fun t' g₁ le₁ readsT => ?_
  · obtain ⟨atBase, atTail, evals, ⟨leaves, _⟩, clear, low, high, above, before, fits⟩ :=
      eval s m hp
    rw [headSize_cons] at before
    rw [tails_cons, List.length_append, length_tailOf] at fits
    refine ⟨atBase, ?_, atTail, by rw [List.map_take, evals], leaves, clear, low, high, above,
      by omega, by omega⟩
    rw [eval_plus, atBase, ← BitVec.ofNat_add]
  · refine rest (ws.drop τ.size) base t' xs (ls.drop τ.size) B (h + 32 * τ.headSize)
      (Tw + tailWords τ x) lo use g₁ _ smallRest (Put.stable (stable.mono le₁.vars) readsT)
      (Reads.drop (readsWs.mono le₁.vars) _) (readsBase.mono le₁.vars) readsT
      (fun s m put => ?_) fun t'' g₂ le₂ readsT' => ?_
    · obtain ⟨m₀, hp, wrote, _, _, at_⟩ := put
      obtain ⟨atBase, _, evals, ⟨_, leaves⟩, clear, low, high, above, before, fits⟩ :=
        eval s m₀ hp
      rw [headSize_cons] at before
      rw [tails_cons, List.length_append, length_tailOf] at fits
      have heap : m.heap = m₀.heap := by rw [wrote.rest]
      refine ⟨atBase, by rw [at_]; congr 1; omega, by rw [List.map_drop, evals],
        LeavesAll.wrote wrote (fun i r => by unfold Spans Within at r; omega) high leaves, clear,
        by omega, by omega, by omega, by omega, by omega⟩
    · refine (cont t'' g₂ (le₁.trans le₂) readsT').mono fun k g₃ does => does.weaken
        fun s m both => ?_
      obtain ⟨m₁, ⟨m₀, hp, rest₁⟩, rest₂⟩ := both
      obtain ⟨_, _, _, _, _, _, _, _, before, _⟩ := eval s m₀ hp
      rw [headSize_cons] at before
      rw [heads_cons, tails_cons]
      refine Puts.then (t' := t') ?_ ?_
      · rw [length_headOf, length_heads]
        omega
      · rw [length_headOf, length_tailOf]
        exact ⟨m₁, put_puts ⟨m₀, hp, rest₁⟩, rest₂⟩

end Omegyu.Compile.Codec
