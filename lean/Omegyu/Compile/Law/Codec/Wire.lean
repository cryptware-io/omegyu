import Omegyu.Compile.Law.Codec.Encode
import Omegyu.Compile.Law.Codec.ReturnSize
import Omegyu.Compile.Law.Codec.Allocate
import Omegyu.Compile.Law.Lower.Scratch

/-!
# ABI bytes at a continuation

A log or return consumes the full tuple. A call or error also consumes
the last four bytes of the selector word immediately preceding the tuple.
The consumer needs only the bytes and the fact that reading them misses
the cells reserved for the emitter.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

def wireBytes (sel : Option U256) (out : List U256) : ByteArray :=
  match sel with
  | none => wordBytes out
  | some tag => tag.toBytes.extract 28 32 ++ wordBytes out

def Available (c : Ir.Context) (ρ : Ir.Vars) (m : Ir.Machine) (offset size : Ir.Expr)
    (data : ByteArray) : Prop :=
  Ir.Cells.hit c.cells (offset.eval c ρ).toNat (size.eval c ρ).toNat = false ∧
    m.memory.read (offset.eval c ρ).toNat (size.eval c ρ).toNat = data

/-- Only memory changes and all live inputs keep their values. -/
def Prepared (S : Setting) (pre : Ir.Scope → Ir.Machine → Prop)
    (offset size : Ir.Expr) (data : ByteArray) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  (∃ m₀, pre s m₀ ∧ m = { m₀ with memory := m.memory } ∧ Retains S.floor m₀ m) ∧
    Available S.c s.vars m offset size data

theorem read_wordsAt (M : Ir.Memory) (B n : Nat) :
    M.read B (32 * n) = wordBytes (wordsAt M B n) := by
  apply ByteArray.ext_toList
  have load : M.loadWord = wordOf M := funext (loadWord_wordOf M)
  rw [Ir.Memory.toList_read, toList_wordBytes]
  change _ = Bytes.unpack (wordsFrom M.loadWord B n)
  rw [load, unpack_wordsFrom]
  apply List.ext_getElem <;> simp [bytesOf]

theorem read_wire {M : Ir.Memory} {B : Nat} {sel : Option U256} {out : List U256}
    (all : M.read B (32 * (sel.toList.length + out.length)) = wordBytes (sel.toList ++ out)) :
    M.read (B + 28 * sel.toList.length) (4 * sel.toList.length + 32 * out.length) =
      wireBytes sel out := by
  cases sel with
  | none => simpa [wireBytes] using all
  | some tag =>
    simp only [Option.toList_some, List.length_singleton, List.singleton_append,
      wordBytes_cons, Nat.mul_one] at all ⊢
    have read := Ir.Memory.read_write_within M B 28 (4 + 32 * out.length)
      (tag.toBytes ++ wordBytes out)
      (by rw [ByteArray.size_append, U256.size_toBytes, size_wordBytes]; omega)
    have same := Ir.Memory.write_read M B (32 * (1 + out.length))
    rw [all] at same
    rw [same, show 28 + (4 + 32 * out.length) = tag.toBytes.size + (wordBytes out).size by
      rw [U256.size_toBytes, size_wordBytes]; omega,
      extract_append_after _ _ _ (by rw [U256.size_toBytes]; omega), U256.size_toBytes] at read
    exact read

/-- Storing a selector immediately above the live heap preserves every
input, including pointers to nested dynamic values. -/
theorem store_tag {c : Ir.Context} {pre : Ir.Scope → Ir.Machine → Prop}
    {Q : Ir.Outcome → Prop} {buffer : Ir.Expr} {code : Ir.Code} (sel : Option U256)
    (eval : ∀ s m, pre s m → buffer.eval c s.vars = BitVec.ofNat 256 m.heap ∧
      m.heap < 2 ^ 64 ∧ ∀ cells, c.cells = some cells → cells.hi ≤ m.heap)
    (cont : Does c code (fun s m => ∃ m₀, pre s m₀ ∧
      Wrote m₀ m (Within m₀.heap (32 * sel.toList.length)) ∧
      wordsAt m.memory m₀.heap sel.toList.length = sel.toList) Q) :
    Does c (storeAt buffer (sel.toList.map .lit) code) pre Q := by
  cases sel with
  | none => exact fun s m h => cont s m ⟨m, h, Wrote.refl _ _, rfl⟩
  | some tag =>
    intro s m h
    obtain ⟨addr, high, guard⟩ := eval s m h
    simp only [Option.toList_some, List.map_cons, List.map_nil, storeAt, Ir.Code.run, addr,
      toNat_lit (show m.heap < 2 ^ 256 by omega), hit_above guard, Bool.false_eq_true, ↓reduceIte]
    exact cont _ _ ⟨m, h, Wrote.storeWord _ _ _, wordsAt_storeWord _ _ _⟩

theorem prepared_static {S : Setting} {pre : Ir.Scope → Ir.Machine → Prop}
    {s : Ir.Scope} {m : Ir.Machine} (hp : pre s m) (heap : Heap S.c S.lo m)
    (sel : Option U256) (out : List U256)
    (room : 32 * (sel.toList.length + out.length) ≤ S.lo) :
    Prepared S pre (lit (28 * sel.toList.length)) (lit (4 * sel.toList.length + 32 * out.length))
      (wireBytes sel out) s { m with memory := m.memory.write 0 (wordBytes (sel.toList ++ out)) } := by
  have small := Nat.lt_of_le_of_lt heap.low heap.high
  have size : (wordBytes (sel.toList ++ out)).size = 32 * (sel.toList.length + out.length) := by
    rw [size_wordBytes, List.length_append]
  refine ⟨⟨m, hp, rfl, Retains.scratch ?_ rfl⟩, ?_⟩
  · intro i hi
    have := S.scratch_le_floor
    exact (Ir.Memory.write_apart _ (.inr (by omega))).symm
  · unfold Available
    rw [eval_lit, eval_lit, toNat_lit (by omega), toNat_lit (by omega)]
    refine ⟨Ir.Cells.hit_below S.guard (by omega), ?_⟩
    have h := Ir.Memory.read_write_within m.memory 0 0 (32 * (sel.toList.length + out.length))
      (wordBytes (sel.toList ++ out)) (by omega)
    rw [Nat.zero_add, Nat.zero_add, ← size, ByteArray.extract_zero_size, size] at h
    simpa only [Nat.zero_add] using read_wire (sel := sel) (out := out) h

theorem prepared_dynamic {S : Setting} {pre : Ir.Scope → Ir.Machine → Prop}
    {s : Ir.Scope} {m m₁ m₂ : Ir.Machine} (hp : pre s m) (heap : Heap S.c S.lo m)
    {sel : Option U256} {out : List U256} {buffer size : Ir.Expr}
    (ptr : buffer.eval S.c s.vars = BitVec.ofNat 256 m.heap)
    (tag : Wrote m m₁ (Within m.heap (32 * sel.toList.length)))
    (header : wordsAt m₁.memory m.heap sel.toList.length = sel.toList)
    (w : Wrote m₁ m₂ (Within (m.heap + 32 * sel.toList.length) (32 * out.length)))
    (words : wordsAt m₂.memory (m.heap + 32 * sel.toList.length) out.length = out)
    (count : size.eval S.c s.vars = BitVec.ofNat 256 (32 * out.length))
    (fit : m.heap + 32 * sel.toList.length + 32 * out.length < 2 ^ 256) :
    Prepared S pre (plus buffer (28 * sel.toList.length)) (plus size (4 * sel.toList.length))
      (wireBytes sel out) s m₂ := by
  have wrote : Wrote m m₂ (fun i => m.heap ≤ i) :=
    tag.trans w (fun _ h => h.1) (fun i h => Nat.le_trans (Nat.le_add_right _ _) h.1)
  have keep : Retains S.floor m m₂ := fun _ _ _ h =>
    Leaves.wrote wrote (fun _ h => h) heap.high h
  refine ⟨⟨m, hp, wrote.rest, keep⟩, ?_⟩
  unfold Available
  rw [eval_plus, eval_plus, ptr, count, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    toNat_lit (by omega), toNat_lit (by omega), Nat.add_comm (32 * out.length)]
  refine ⟨hit_above fun cells eq => Nat.le_trans (heap.guarded cells eq) (Nat.le_add_right _ _),
    read_wire ?_⟩
  rw [read_wordsAt, wordsAt_append, words, wordsAt_wrote w (by
    intro i low high inside
    exact Nat.not_le_of_lt high inside.1), header]

end Omegyu.Compile.Codec
