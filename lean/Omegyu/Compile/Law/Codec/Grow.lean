import Omegyu.Compile.Law.Codec.Pad
import Omegyu.Compile.Law.Lower.Scratch

/-!
# Memory allocated past the heap

Values in memory lie from `lo` up to the heap (`Leaves`), so each keeps its
value when memory changes only from the heap on and the heap grows
(`Leaves.grow`, `Env.grow`), as when code allocates memory and writes
there.  `Grown m m'`: the machine `m'` is `m` with such a change.
-/

namespace Omegyu.Compile.Codec

open Sim

/-- Memory that agrees on a word's bytes reads the same word. -/
theorem loadWord_agree {M M' : Ir.Memory} {p : Nat}
    (agree : ∀ i, p ≤ i → i < p + 32 → M i = M' i) : M.loadWord p = M'.loadWord p := by
  rw [loadWord_wordOf, loadWord_wordOf]
  exact (wordOf_eq_iff _ _ _ _).mpr fun i lt => agree _ (by omega) (by omega)

theorem wordsAt_agree {M M' : Ir.Memory} {p n : Nat}
    (agree : ∀ i, p ≤ i → i < p + 32 * n → M i = M' i) : wordsAt M p n = wordsAt M' p n := by
  simp only [wordsAt]
  apply List.map_congr_left
  intro i mem
  simp only [List.mem_range] at mem
  exact loadWord_agree fun j low high => agree j (by omega) (by omega)

theorem Text.grow {M M' : Ir.Memory} {lo heap heap' p : Nat} {v : List UInt8}
    (agree : ∀ i, lo ≤ i → i < heap → M i = M' i) (le : heap ≤ heap') (high : heap' < 2 ^ 64)
    (text : Text M lo heap p v) : Text M' lo heap' p v := by
  obtain ⟨low, top, _, length, words⟩ := text
  refine ⟨low, by omega, high, ?_, ?_⟩
  · rw [← loadWord_agree fun i a b => agree i (by omega) (by omega)]; exact length
  · rw [← wordsAt_agree fun i a b => agree i (by omega) (by omega)]; exact words

mutual
/-- The leaves of a value are the same in memory that agrees from `lo` up
to the heap, and with a greater heap below `2 ^ 64`. -/
theorem Leaves.grow {M M' : Ir.Memory} {lo heap heap' : Nat}
    (agree : ∀ i, lo ≤ i → i < heap → M i = M' i) (le : heap ≤ heap') (high : heap' < 2 ^ 64) :
    (τ : Ty) → (v : τ.denote) → (ws : List U256) → Leaves M lo heap τ v ws →
      Leaves M' lo heap' τ v ws
  | .tuple τs _, vs, ws, leaves => LeavesAll.grow agree le high τs vs ws leaves
  | .vector a _ _, vs, ws, leaves => by
    obtain ⟨length, each⟩ := leaves
    exact ⟨length, fun i lt => Leaves.grow agree le high a _ _ (each i lt)⟩
  | .bytes, _, _, leaves => by
    obtain ⟨p, rfl, text⟩ := leaves
    exact ⟨p, rfl, Text.grow agree le high text⟩
  | .string, _, _, leaves => by
    obtain ⟨p, rfl, text⟩ := leaves
    exact ⟨p, rfl, Text.grow agree le high text⟩
  | .array a, vs, _, leaves => by
    obtain ⟨p, rfl, low, top, _, count, each⟩ := leaves
    refine ⟨p, rfl, low, by omega, high, ?_, fun i lt => ?_⟩
    · rw [← loadWord_agree fun j x y => agree j (by omega) (by omega)]; exact count
    · have within : 32 * a.size * i + 32 * a.size ≤ 32 * a.size * vs.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt
      rw [← wordsAt_agree fun j x y => agree j (by omega) (by omega)]
      exact Leaves.grow agree le high a _ _ (each i lt)
  | .sum τs _ _, v, ws, leaves => by
    obtain ⟨tag, rest⟩ := leaves
    exact ⟨tag, LeavesAll.grow agree le high τs _ _ rest⟩
  | .uint _, _, _, leaves | .int _, _, _, leaves | .address, _, _, leaves
  | .bool, _, _, leaves | .fixed _, _, _, leaves | .wide _, _, _, leaves => leaves
/-- `Leaves.grow` of the members of a tuple. -/
theorem LeavesAll.grow {M M' : Ir.Memory} {lo heap heap' : Nat}
    (agree : ∀ i, lo ≤ i → i < heap → M i = M' i) (le : heap ≤ heap') (high : heap' < 2 ^ 64) :
    (τs : List Ty) → (vs : Values τs) → (ws : List U256) → LeavesAll M lo heap τs vs ws →
      LeavesAll M' lo heap' τs vs ws
  | [], _, _, leaves => leaves
  | τ :: τs, (x, xs), ws, leaves => by
    obtain ⟨first, rest⟩ := leaves
    exact ⟨Leaves.grow agree le high τ x _ first, LeavesAll.grow agree le high τs xs _ rest⟩
end

mutual
/-- A value in memory from `lo` is in memory from below `lo` too. -/
theorem Leaves.lower {M : Ir.Memory} {lo lo' heap : Nat} (le : lo' ≤ lo) :
    (τ : Ty) → (x : τ.denote) → (ws : List U256) → Leaves M lo heap τ x ws →
      Leaves M lo' heap τ x ws
  | .tuple τs _, xs, ws, leaves => LeavesAll.lower le τs xs ws leaves
  | .vector a _ _, _, _, ⟨len, each⟩ => ⟨len, fun i lt => Leaves.lower le a _ _ (each i lt)⟩
  | .bytes, _, _, ⟨p, rfl, text⟩ | .string, _, _, ⟨p, rfl, text⟩ =>
    ⟨p, rfl, Nat.le_trans le text.1, text.2⟩
  | .array a, _, _, ⟨p, rfl, low, top, high, count, each⟩ =>
    ⟨p, rfl, Nat.le_trans le low, top, high, count, fun i lt => Leaves.lower le a _ _ (each i lt)⟩
  | .sum τs _ _, _, _, ⟨tag, rest⟩ => ⟨tag, LeavesAll.lower le τs _ _ rest⟩
  | .uint _, _, _, leaves | .int _, _, _, leaves | .address, _, _, leaves
  | .bool, _, _, leaves | .fixed _, _, _, leaves | .wide _, _, _, leaves => leaves
/-- `Leaves.lower` of the members of a tuple. -/
theorem LeavesAll.lower {M : Ir.Memory} {lo lo' heap : Nat} (le : lo' ≤ lo) :
    (τs : List Ty) → (xs : Values τs) → (ws : List U256) → LeavesAll M lo heap τs xs ws →
      LeavesAll M lo' heap τs xs ws
  | [], _, _, leaves => leaves
  | τ :: τs, (x, xs), _, ⟨first, rest⟩ =>
    ⟨Leaves.lower le τ x _ first, LeavesAll.lower le τs xs _ rest⟩
end

/-- `m'` is `m` with a greater heap, below `2 ^ 64`, and memory changed from
the heap of `m` on only. -/
structure Grown (m m' : Ir.Machine) : Prop where
  le : m.heap ≤ m'.heap
  high : m'.heap < 2 ^ 64
  agree : ∀ i < m.heap, m.memory i = m'.memory i
  rest : m' = { m with memory := m'.memory, heap := m'.heap }

theorem Grown.refl {m : Ir.Machine} (high : m.heap < 2 ^ 64) : Grown m m :=
  ⟨Nat.le_refl _, high, fun _ _ => rfl, rfl⟩

theorem Grown.trans {m m' m'' : Ir.Machine} (a : Grown m m') (b : Grown m' m'') : Grown m m'' where
  le := Nat.le_trans a.le b.le
  high := b.high
  agree i lt := (a.agree i lt).trans (b.agree i (by have := a.le; omega))
  rest := by rw [b.rest, a.rest]

/-- A machine grown from `m₀`, with memory changed from the heap of `m₀`
on, is grown from `m₀`. -/
theorem Grown.store {m₀ m : Ir.Machine} (grown : Grown m₀ m) {M : Ir.Memory}
    (agree : ∀ k < m₀.heap, M k = m.memory k) : Grown m₀ { m with memory := M } where
  le := grown.le
  high := grown.high
  agree k lt := (grown.agree k lt).trans (agree k lt).symm
  rest := by rw [grown.rest]

/-- Each source variable keeps its value when the machine grows. -/
theorem Grown.retains {m m' : Ir.Machine} (grown : Grown m m') (lo : Nat) :
    Retains lo m m' :=
  Leaves.grow (fun i _ lt => grown.agree i lt) grown.le grown.high

theorem Env.grow {c : Ir.Context} {Γ : Pairs Ty.denote Words} {ρ : Ir.Vars} {m m' : Ir.Machine}
    {lo : Nat} (env : Sim.Env c Γ ρ m lo) (grown : Grown m m') : Sim.Env c Γ ρ m' lo :=
  (grown.retains lo).env env

/-- The heap keeps its bounds when the machine grows. -/
theorem Heap.grow {c : Ir.Context} {lo : Nat} {m m' : Ir.Machine} (heap : Heap c lo m)
    (grown : Grown m m') : Heap c lo m' :=
  ⟨Nat.le_trans heap.low grown.le, grown.high,
    fun cells found => Nat.le_trans (heap.guarded cells found) grown.le⟩

/-- A predicate of scopes and machines that holds on as the machine grows. -/
def GrowStable (pre : Ir.Scope → Ir.Machine → Prop) : Prop :=
  ∀ s m m', pre s m → Grown m m' → pre s m'

end Omegyu.Compile.Codec
