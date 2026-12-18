import Omegyu.Compile.Law.Lower.StorageWalk

/-!
# Filling an array while allocating nested payloads

The outer buffer is reserved in full before its first element is read.
Every pointer installed in the buffer points past it. Writing the next
element's leaves therefore preserves both earlier leaves and their data.
-/

namespace Omegyu.Compile.Sim.StorageArray

structure Filling (S : Setting) (a : Ty) (xs : List a.denote) (P i : Nat)
    (m m' : Ir.Machine) : Prop where
  heap : Heap S.c S.lo m'
  le : m.heap ≤ m'.heap
  agree : ∀ j, S.floor ≤ j → j < P + 32 → m.memory j = m'.memory j
  rest : m' = {m with memory := m'.memory, heap := m'.heap}
  items : ∀ k, k < i → ∀ hk : k < xs.length,
    Leaves m'.memory m.heap m'.heap a xs[k] (wordsAt m'.memory (address P a.size k) a.size)

variable {S : Setting} {a : Ty} {xs : List a.denote} {P i : Nat}
  {m m₁ m₂ : Ir.Machine} {ws : List U256}

theorem Filling.next (low : S.floor ≤ P) (bound : address P a.size xs.length ≤ m.heap)
    (hi : i < xs.length) (prior : Filling S a xs P i m m₁)
    (got : Fetched S a xs[i] m₁ ws m₂) :
    Filling S a xs P (i + 1) m
      {m₂ with memory := storedAt m₂.memory (address P a.size i) ws} := by
  have len := Leaves.length a _ _ got.fresh
  have edge : address P a.size i + 32 * ws.length ≤ m.heap := by
    have le := Nat.mul_le_mul_left (32 * a.size) hi
    rw [Nat.mul_succ] at le
    rw [len]
    unfold address at bound ⊢
    omega
  have grows := prior.le
  have above : P + 32 ≤ address P a.size i := Nat.le_add_right _ _
  let M := storedAt m₂.memory (address P a.size i) ws
  have high : ∀ j, m.heap ≤ j → M j = m₂.memory j :=
    fun j hj => storedAt_outside _ _ _ _ (.inr (Nat.le_trans edge hj))
  have before : ∀ j, S.floor ≤ j → j < address P a.size i → m₁.memory j = M j := by
    intro j lo hi
    unfold M
    rw [storedAt_outside _ _ _ _ (.inl hi), got.agree j lo (by omega)]
  refine ⟨got.heap.machine rfl, Nat.le_trans prior.le got.le,
    fun j lo hj => (prior.agree j lo hj).trans (before j lo (by omega)), ?_, ?_⟩
  · rw [got.rest, prior.rest]
  · intro k hk lt
    change Leaves M m.heap m₂.heap _ _ (wordsAt M _ _)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | earlier
    · have eq : wordsAt M (address P a.size k) a.size = ws := by
        have e := wordsAt_storedAt m₂.memory (address P a.size k) ws 0 a.size (by omega)
        rw [Nat.mul_zero, Nat.add_zero, List.drop_zero, List.take_of_length_le (Nat.le_of_eq len)] at e
        exact e
      rw [eq]
      exact Leaves.congr (fun j hj => (high j hj).symm) _ _ _
        (Codec.Leaves.lower prior.le _ _ _ got.fresh)
    · have gap := Nat.mul_le_mul_left (32 * a.size) earlier
      rw [Nat.mul_succ] at gap
      have eq : wordsAt m₁.memory (address P a.size k) a.size =
          wordsAt M (address P a.size k) a.size := by
        apply Codec.wordsAt_agree
        intro j lo hj
        unfold address at lo hj
        apply before j (by omega)
        unfold address
        omega
      rw [← eq]
      exact Codec.Leaves.grow (fun j lo hj =>
        (got.agree j (by omega) hj).trans (high j lo).symm)
        got.le got.heap.high _ _ _ (prior.items k earlier lt)

theorem Filling.complete (heap : Heap S.c S.lo m) (grow : Codec.Grown m m₁)
    (top : m₁.heap = m.heap + (32 * a.size * xs.length + 32)) (few : xs.length < 2 ^ 256)
    (done : Filling S a xs m.heap xs.length (StorageHeader.withLength m₁ m.heap xs.length) m₂) :
    Fetched S (.array a) xs m [BitVec.ofNat 256 m.heap] m₂ := by
  have low : S.floor ≤ m.heap := heap.top.low
  have high := heap.high
  have le : m₁.heap ≤ m₂.heap := done.le
  refine ⟨?_, low, Nat.le_trans grow.le le, ?_, done.heap, ?_⟩
  · refine ⟨BitVec.ofNat 256 m.heap, rfl, ?_⟩
    rw [Codec.toNat_lit (by omega)]
    refine ⟨Nat.le_refl _, by omega, done.heap.high, ?_, fun i hi =>
      Codec.Leaves.lower grow.le _ _ _ (done.items i hi hi)⟩
    have eq := Codec.loadWord_agree (p := m.heap)
      fun i lo hi => done.agree i (Nat.le_trans low lo) hi
    rw [← eq]
    simp only [StorageHeader.withLength, loadWord_storeWord_self, Codec.toNat_lit few]
  · intro j lo hj
    rw [← done.agree j lo (by omega), grow.agree j hj]
    exact (Ir.Memory.write_apart _ (.inl hj)).symm
  · rw [done.rest, grow.rest]
    rfl

end Omegyu.Compile.Sim.StorageArray
