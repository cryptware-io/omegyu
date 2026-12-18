import Omegyu.Compile.Law.Codec.ArrayChecked

/-!
# Reading an array of static values

An array of static elements already has its in-memory representation.
`arrayStatic_does` proves the size check and validation of each element
for both a borrowed span and a calldata copy. The copy may exhaust memory.

Mutation check. Requiring an extra word beyond the last element breaks
the bounds check in `arrayStatic_does`.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- `Lay` of an array of static values. -/
theorem lay_array_static {W : Nat → U256} {stop limit b : Nat} {a : Ty}
    (static : a.dynamic = false) {xs : List a.denote} {h t : Nat} :
    Lay W stop limit b (.array a) xs h t ↔ W (b + h) = BitVec.ofNat 256 t ∧
      W (b + t) = BitVec.ofNat 256 xs.length ∧ (a.size = 0 → xs.length ≤ limit) ∧
      wordsFrom W (b + t + 32) (xs.length * a.size) = (xs.map a.encode).flatten ∧
      b + t + 32 + 32 * (xs.length * a.size) ≤ stop := by
  simp only [Lay, static, Bool.false_eq_true, ↓reduceIte]

/-- The bytes an array of `N` values of `k` words takes. -/
theorem span_count_eval (c : Ir.Context) (ρ : Ir.Vars) (count : Ir.Expr) (k N : Nat)
    (hc : count.eval c ρ = BitVec.ofNat 256 N) (nLt : N < 2 ^ 64) (kLe : k ≤ 2 ^ 64) :
    (plus (times count (32 * k)) 32).eval c ρ = BitVec.ofNat 256 (32 * (N * k) + 32) := by
  have prod : N * k ≤ N * 2 ^ 64 := Nat.mul_le_mul_left N kLe
  rw [eval_plus, times_eval c ρ count (32 * k) N hc (by omega) (by omega)
    (by rw [Nat.mul_left_comm]; omega), ← BitVec.ofNat_add, Nat.mul_left_comm]

/-- The first word of a copy of the payload. -/
theorem first_copied {M : Ir.Memory} {c : Ir.Context} {d : Payload c} {P A n : Nat}
    (copied : ∀ j < n, M (P + j) = d.bytes (A + j)) (le : 32 ≤ n) :
    M.loadWord P = d.word A := by
  have := wordsAt_copied (k := 1) copied (by omega)
  simpa [wordsAt, wordsFrom] using this

/-- The words of the value `i` of an array copied from the payload. -/
theorem chunk_copied {M : Ir.Memory} {c : Ir.Context} {d : Payload c} {P A N k i : Nat}
    (copied : ∀ j < 32 * (N * k) + 32, M (P + j) = d.bytes (A + j)) (lt : i < N) :
    wordsAt M (P + 32 + 32 * k * i) k = wordsFrom d.word (A + 32 + 32 * (i * k)) k := by
  have e₁ : 32 * k * i = 32 * (i * k) := by rw [Nat.mul_assoc, Nat.mul_comm k i]
  have e₂ : i * k + k ≤ N * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k lt
  refine wordsAt_copied (n := 32 * k) (fun j hj => ?_) (Nat.le_refl _)
  rw [e₁, show P + 32 + 32 * (i * k) + j = P + (32 + 32 * (i * k) + j) by omega,
    copied _ (by omega)]
  congr 1
  omega

/-- The values of an array copied from the payload encode values when
the data holds them. -/
theorem encoded_copied {M : Ir.Memory} {c : Ir.Context} {d : Payload c} {P A N : Nat} {a : Ty}
    (static : a.dynamic = false)
    (copied : ∀ j < 32 * (N * a.size) + 32, M (P + j) = d.bytes (A + j)) :
    Encoded M a P N ↔ ∃ xs : List a.denote, xs.length = N ∧
      wordsFrom d.word (A + 32) (N * a.size) = (xs.map a.encode).flatten := by
  have each := fun x => Ty.length_encode a x static
  constructor
  · intro enc
    obtain ⟨xs, len, chunks⟩ := choose_list N enc
    refine ⟨xs, len, ?_⟩
    rw [← len]
    refine (wordsFrom_flatten _ _ a.size a.encode each xs).mpr fun i lt => ?_
    rw [← chunk_copied copied (len ▸ lt)]
    exact chunks i lt
  · rintro ⟨xs, len, words⟩ i lt
    have lt' : i < xs.length := len ▸ lt
    rw [← len] at words
    refine ⟨xs[i], ?_⟩
    rw [chunk_copied copied lt]
    exact (wordsFrom_flatten _ _ a.size a.encode each xs).mp words i lt'

/-- Reading the values of an array of static values, of count `N`, whose
encoding starts at `b + t`: the code goes on with the address of their
span in memory as `ComponentLaw` says. -/
theorem arrayStatic_does {c : Ir.Context} (d : Payload c) {post : Lowering → Ir.Outcome → Prop} (a : Ty)
    (static : a.dynamic = false) (small : a.small = true) (start count tail : Ir.Expr)
    (b h t N fence : Nat) (buf : Buffer) (use : List Ir.Expr → Ir.Expr → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop) (stable : Stable g.nextVar pre)
    (grows : GrowStable pre) (readsStart : Sim.Reads g.nextVar [start])
    (readsCount : Sim.Reads g.nextVar [count]) (readsTail : Sim.Reads g.nextVar [tail])
    (eval : ∀ s m, pre s m → Counted d a b h t N ∧
      start.eval c s.vars = BitVec.ofNat 256 (b + t) ∧
      count.eval c s.vars = BitVec.ofNat 256 N ∧
      tail.eval c s.vars = BitVec.ofNat 256 t ∧ Heap c fence m ∧ buf.Safe c fence ∧ d.Ready buf b s m)
    (bad : (∃ s m, pre s m) → (¬ ∃ x, Payload.Lays d b (.array a) x h t) →
      ∀ g', post g' (.reverted .empty))
    (oom : ∀ g', Sim.AllowsLimit (post g'))
    (cont : ∀ ws t' g₁, g.Le g₁ → Sim.Reads g₁.nextVar ws → Sim.Reads g₁.nextVar [t'] →
      Sat (use ws t') g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
        ∃ x, Payload.Lays d b (.array a) x h t ∧ Decoded buf c s.vars m fence (.array a) x ws ∧
          b + t + 32 * tailWords (.array a) x ≤ d.stop ∧
          t'.eval c s.vars = BitVec.ofNat 256 (t + 32 * tailWords (.array a) x)) (post g₂)) :
    Sat (named (plus (times count (32 * a.size)) 32) fun size => do
        let rest ← d.source.string start size fun p =>
          checked a p count (named (.bin .add tail size) fun tail => use [p] tail)
        return .branch (.bin .gt (.bin .add start size) d.source.stop) revertEmpty rest)
      g fun code g' => Does c code pre (post g') := by
  have sizeLe := size_le_of_small a small
  let Z := d.stop
  let A := b + t
  let S := 32 * (N * a.size) + 32
  let lo := buf.lo
  have facts (s : Ir.Scope) (m : Ir.Machine) (hp : pre s m) :
      Z < 2 ^ 64 ∧ N < 2 ^ 64 ∧ N * a.size ≤ N * 2 ^ 64 :=
    ⟨(eval s m hp).1.fits, (eval s m hp).1.small, Nat.mul_le_mul_left N sizeLe⟩
  -- The bytes the array takes.
  refine named_does stable (Reads.plus (Reads.times readsCount _) 32)
    fun size g₁ le₁ readsSize => ?_
  let pre₁ s m := pre s m ∧ size.eval c s.vars = BitVec.ofNat 256 S
  refine (?_ : Sat _ g₁ fun code g' => Does c code pre₁ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨hp, same⟩ => ⟨hp, by
      rw [same, span_count_eval c s.vars count a.size N (eval s m hp).2.2.1
        (facts s m hp).2.1 sizeLe]⟩
  have stable₁ : Stable g₁.nextVar pre₁ := Stable.var (stable.mono le₁.vars) readsSize _
  -- They lie within the data.
  refine check_sat ?_ ?_
  · intro ⟨s, m, hp, nz⟩
    obtain ⟨counted, hs, _⟩ := eval s m hp.1
    obtain ⟨Zlt, nLt, prod⟩ := facts s m hp.1
    have room := counted.room
    refine bad ⟨s, m, hp.1⟩ (fun ⟨xs, lay⟩ => nz ?_)
    have ends := ((lay_array_static static).mp lay).2.2.2.2
    rw [counted.length lay] at ends
    rw [gt_eval]
    show (start.eval c s.vars + size.eval c s.vars).toNat ≤ _
    rw [hs, hp.2, ← BitVec.ofNat_add, (eval s m hp.1).2.2.2.2.2.2.stopEval,
      toNat_lit (by omega), toNat_lit (by omega)]
    omega
  let pre₂ s m := pre₁ s m ∧ A + S ≤ Z
  refine (?_ : Sat _ g₁ fun code g' => Does c code pre₂ (post g')).mono
    fun code g' does => does.weaken fun s m ⟨hp, z⟩ => ⟨hp, by
      obtain ⟨counted, hs, _⟩ := eval s m hp.1
      obtain ⟨Zlt, nLt, prod⟩ := facts s m hp.1
      have room := counted.room
      rw [gt_eval] at z
      change (start.eval c s.vars + size.eval c s.vars).toNat ≤ _ at z
      rw [hs, hp.2, ← BitVec.ofNat_add, (eval s m hp.1).2.2.2.2.2.2.stopEval, toNat_lit (by omega),
        toNat_lit (by omega)] at z
      exact z⟩
  have stable₂ : Stable g₁.nextVar pre₂ := Stable.and stable₁ (Stable.const _)
  have grows₂ : GrowStable pre₂ := GrowStable.and (GrowStable.and grows _) _
  -- An array of static elements already has its in-memory layout.
  refine d.span_does start size A S fence buf _ g₁ pre₂ stable₂ grows₂ (readsStart.mono le₁.vars)
    readsSize (fun s m hp => ?_) oom fun p g₂ le₂ readsP => ?_
  · obtain ⟨counted, hs, _, _, heap, safe, ready⟩ := eval s m hp.1.1
    exact ⟨ready.later (Nat.le_add_right _ _), counted.fits, hs, hp.1.2, by omega, hp.2,
      heap, safe⟩
  let preP (P : Nat) (s : Ir.Scope) (m : Ir.Machine) : Prop := pre₂ s m ∧ lo ≤ P ∧
    p.eval c s.vars = BitVec.ofNat 256 P ∧ P + S ≤ m.heap ∧ (P + S ≤ buf.stop ∨ fence ≤ P) ∧
    ∀ j < S, m.memory (P + j) = d.bytes (A + j)
  refine (Sat.forall (ι := Nat) 0 fun P => checked_does a static small p count _ g₂ (preP P) P N
    readsP (fun s m hp => ?_) (fun ex g' => ?_) (fun g₃ le₃ => ?_)).mono
    fun code g' each s m ⟨hp, heap, low, at_, top, inside, copied⟩ =>
      each heap s m ⟨hp, low, at_, top, inside, copied⟩
  · obtain ⟨⟨⟨h₀, _⟩, _⟩, low, at_, top, _⟩ := hp
    obtain ⟨counted, _, hc, _, heap⟩ := eval s m h₀
    have high := heap.1.high
    have e : 32 * a.size * N = 32 * (N * a.size) := by rw [Nat.mul_assoc, Nat.mul_comm a.size N]
    exact ⟨at_, hc, counted.small, by omega, fun cl found =>
      Nat.le_trans (heap.2.1.clear cl found) low⟩
  · obtain ⟨s, m, ⟨h₂, low, at_, top, inside, copied⟩, no⟩ := ex
    refine bad ⟨s, m, h₂.1.1⟩ (fun ⟨xs, lay⟩ => no ?_) g'
    have len := (eval s m h₂.1.1).1.length lay
    have parts := (lay_array_static static).mp lay
    refine (encoded_copied static copied).mpr ⟨xs, len, ?_⟩
    rw [← len]
    exact parts.2.2.2.1
  -- Where the tails end.
  have stableP : Stable g₃.nextVar fun s m => preP P s m ∧ Encoded m.memory a P N :=
    fun s m v w le ⟨⟨h₂, low, at_, rest⟩, enc⟩ =>
      ⟨⟨stable₂.mono (le₂.trans le₃).vars s m v w le h₂, low,
        ((Stable.eval (c := c) (readsP.mono le₃.vars) _) s m v w le rfl).trans at_, rest⟩, enc⟩
  refine named_does stableP (Reads.bin.mpr ⟨readsTail.mono (le₁.trans (le₂.trans le₃)).vars,
    readsSize.mono (le₂.trans le₃).vars⟩) fun t' g₄ le₄ readsT' => ?_
  refine (cont [p] t' g₄ (le₁.trans (le₂.trans (le₃.trans le₄)))
    (readsP.mono (le₃.trans le₄).vars) readsT').mono fun k g₅ does => does.weaken ?_
  intro s m ⟨⟨⟨h₂, low, at_, top, inside, copied⟩, enc⟩, same⟩
  obtain ⟨counted, _, _, ht, heap⟩ := eval s m h₂.1.1
  obtain ⟨Zlt, nLt, prod⟩ := facts s m h₂.1.1
  have high := heap.1.high
  have ends : A + S ≤ Z := h₂.2
  have each := fun x => Ty.length_encode a x static
  obtain ⟨xs, len, chunks⟩ := choose_list N enc
  have lay : Payload.Lays d b (.array a) xs h t := by
    refine (lay_array_static static).mpr ⟨counted.first, by rw [len]; exact counted.count,
      fun zero => ?_, ?_, by rw [len]; omega⟩
    · have most := counted.most
      simp only [zero, ↓reduceIte] at most
      rw [len]
      exact most
    · refine (wordsFrom_flatten _ _ a.size a.encode each xs).mpr fun i lt => ?_
      rw [← chunk_copied copied (len ▸ lt)]
      exact chunks i lt
  have words : tailWords (.array a) xs = 1 + N * a.size := by
    rw [tailWords_array, static, len]
    rfl
  refine ⟨h₂.1.1, xs, lay, ?_, ?_, ?_⟩
  · refine Resident.range low top high inside
      ⟨BitVec.ofNat 256 P, by simp [at_], ?_, ?_, by omega, ?_,
    fun i lt => ?_⟩
    · rw [toNat_lit (by omega)]
      exact Nat.le_refl _
    · have e : 32 * a.size * xs.length = 32 * (N * a.size) := by
        rw [len, Nat.mul_assoc, Nat.mul_comm a.size N]
      rw [toNat_lit (by omega), e]
      omega
    · rw [toNat_lit (by omega), first_copied copied (by omega), len]
      rw [counted.count, toNat_lit (by omega)]
    · rw [toNat_lit (by omega), chunks i lt]
      exact leaves_encode a static (a.tagsFit_of_small small) xs[i]
  · rw [words]
    omega
  · rw [same, words]
    show tail.eval c s.vars + size.eval c s.vars = _
    rw [ht, h₂.1.2, ← BitVec.ofNat_add]
    congr 1
    omega

end Omegyu.Compile.Codec
