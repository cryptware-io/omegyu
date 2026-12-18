import Omegyu.Compile.Law.Lower.Bytes
import Omegyu.Compile.Law.Lower.Word

/-!
# Scratch memory

Code writes words below `lo` to hash them and for the data of an event, an
error or a result.  Values in memory lie from `lo` on (`Leaves`), so every
source variable keeps its value across such a write (`Env.scratch`), and
across any change of the machine that keeps its memory and heap
(`Env.machine`).  `run_storeWords`: the code `storeWords` makes writes the
bytes of its words, missing guarded cells above them.
-/

namespace Omegyu.Compile.Sim

theorem wordsAt_congr {M M' : Ir.Memory} {lo p : Nat} (agree : ∀ i, lo ≤ i → M i = M' i)
    (above : lo ≤ p) (n : Nat) : wordsAt M p n = wordsAt M' p n := by
  simp only [wordsAt]
  apply List.map_congr_left
  intro i _
  exact Ir.Memory.loadWord_congr agree (by omega)

theorem Text.congr {M M' : Ir.Memory} {lo heap p : Nat} {v : List UInt8}
    (agree : ∀ i, lo ≤ i → M i = M' i) (text : Text M lo heap p v) : Text M' lo heap p v := by
  obtain ⟨low, high, bounded, length, words⟩ := text
  refine ⟨low, high, bounded, ?_, ?_⟩
  · rw [← Ir.Memory.loadWord_congr agree low]; exact length
  · rw [← wordsAt_congr agree (by omega)]; exact words

mutual
/-- The leaves of a value are the same in memory that agrees from `lo` on. -/
theorem Leaves.congr {M M' : Ir.Memory} {lo heap : Nat} (agree : ∀ i, lo ≤ i → M i = M' i) :
    (τ : Ty) → (v : τ.denote) → (ws : List U256) → Leaves M lo heap τ v ws →
      Leaves M' lo heap τ v ws
  | .tuple τs _, vs, ws, leaves => LeavesAll.congr agree τs vs ws leaves
  | .vector a _ _, vs, ws, leaves => by
    obtain ⟨length, each⟩ := leaves
    exact ⟨length, fun i lt => Leaves.congr agree a _ _ (each i lt)⟩
  | .bytes, _, _, leaves => by
    obtain ⟨p, rfl, text⟩ := leaves
    exact ⟨p, rfl, text.congr agree⟩
  | .string, _, _, leaves => by
    obtain ⟨p, rfl, text⟩ := leaves
    exact ⟨p, rfl, text.congr agree⟩
  | .array a, vs, _, leaves => by
    obtain ⟨p, rfl, low, high, bounded, count, each⟩ := leaves
    refine ⟨p, rfl, low, high, bounded, ?_, fun i lt => ?_⟩
    · rw [← Ir.Memory.loadWord_congr agree low]; exact count
    · rw [← wordsAt_congr agree (by omega)]
      exact Leaves.congr agree a _ _ (each i lt)
  | .sum τs _ _, v, ws, leaves => by
    obtain ⟨tag, rest⟩ := leaves
    exact ⟨tag, LeavesAll.congr agree τs _ _ rest⟩
  | .uint _, _, _, leaves | .int _, _, _, leaves | .address, _, _, leaves
  | .bool, _, _, leaves | .fixed _, _, _, leaves | .wide _, _, _, leaves => leaves
/-- `Leaves.congr` of the members of a tuple. -/
theorem LeavesAll.congr {M M' : Ir.Memory} {lo heap : Nat} (agree : ∀ i, lo ≤ i → M i = M' i) :
    (τs : List Ty) → (vs : Values τs) → (ws : List U256) → LeavesAll M lo heap τs vs ws →
      LeavesAll M' lo heap τs vs ws
  | [], _, _, leaves => leaves
  | τ :: τs, (x, xs), ws, leaves => by
    obtain ⟨first, rest⟩ := leaves
    exact ⟨Leaves.congr agree τ x _ first, LeavesAll.congr agree τs xs _ rest⟩
end

/-- Source variables keep their values across writes below `lo`. -/
theorem Retains.scratch {m m' : Ir.Machine} {lo : Nat}
    (agree : ∀ i, lo ≤ i → m.memory i = m'.memory i) (heap : m'.heap = m.heap) :
    Retains lo m m' := by
  unfold Retains
  rw [heap]
  exact Leaves.congr agree

theorem Env.scratch {c : Ir.Context} {Γ : Pairs Ty.denote Words} {ρ : Ir.Vars} {m : Ir.Machine}
    {lo : Nat} (env : Env c Γ ρ m lo) {M : Ir.Memory} (agree : ∀ i, lo ≤ i → m.memory i = M i) :
    Env c Γ ρ { m with memory := M } lo :=
  fun p mem => Leaves.congr agree _ _ _ (env p mem)

/-- Source variables keep their values on a machine with the same memory
and heap. -/
theorem Env.machine {c : Ir.Context} {Γ : Pairs Ty.denote Words} {ρ : Ir.Vars}
    {m m' : Ir.Machine} {lo : Nat} (env : Env c Γ ρ m lo) (memory : m'.memory = m.memory)
    (heap : m'.heap = m.heap) : Env c Γ ρ m' lo := by
  intro p mem
  have rep := env p mem
  unfold Rep at rep ⊢
  rw [memory, heap]
  exact rep

/-- The code of `storeWords` writes the bytes of its words, when they end
below the guarded cells. -/
theorem run_storeWords (c : Ir.Context) (s : Ir.Scope) (rest : Ir.Code) :
    (offset : Nat) → (es : List Ir.Expr) → (m : Ir.Machine) →
      offset + 32 * es.length < 2 ^ 256 →
      (∀ g, c.cells = some g → offset + 32 * es.length ≤ g.lo) →
      (storeWords offset es rest).run c s m =
        rest.run c s
          { m with memory := m.memory.write offset (wordBytes (es.map (·.eval c s.vars))) }
  | offset, [], m, _, _ => by
    simp only [storeWords, List.map_nil, wordBytes_nil, Ir.Memory.write_empty]
  | offset, e :: es, m, small, guard => by
    have fits : (BitVec.ofNat 256 offset).toNat = offset := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by simp only [List.length_cons] at small; omega)
    have miss : Ir.Cells.hit c.cells offset 32 = false :=
      Ir.Cells.hit_below guard (by simp only [List.length_cons]; omega)
    simp only [storeWords, Ir.Code.run, lit, Ir.Expr.eval, fits, miss, Bool.false_eq_true,
      ↓reduceIte]
    rw [run_storeWords c s rest (offset + 32) es _ (by simp only [List.length_cons] at small; omega)
      fun g found => by have := guard g found; simp only [List.length_cons] at this; omega]
    simp only [Ir.Memory.storeWord, List.map_cons, wordBytes_cons]
    rw [← Ir.Memory.write_append, U256.size_toBytes]

end Omegyu.Compile.Sim
