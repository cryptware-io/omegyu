import Omegyu.Ir.Semantics

/-!
# Memory read and written

The memory pass uses these laws to forward words, drop writes and
reuse hashes. The byte representation of a word is in `Logic/Bytes.lean`.
-/

namespace Omegyu.Ir.Memory

/-- Bytes read are as many as asked. -/
theorem size_read (M : Memory) (offset size : Nat) : (M.read offset size).size = size := by
  simp [read, ByteArray.size]

/-- A byte read is the byte of memory there. -/
theorem getD_read (M : Memory) {offset size j : Nat} (h : j < size) :
    (M.read offset size).data.getD j 0 = M (offset + j) := by
  simp [read, Array.getD_eq_getD_getElem?, h]

/-- Memories that agree on bytes read the same there. -/
theorem read_congr {M M' : Memory} {offset size : Nat}
    (agree : ∀ j < size, M (offset + j) = M' (offset + j)) :
    M.read offset size = M'.read offset size := by
  simp only [read]
  congr 2
  exact funext fun j => agree j.val j.isLt

/-- A write leaves the bytes apart from it. -/
theorem read_write_apart (M : Memory) {offset size at' : Nat} {data : ByteArray}
    (apart : offset + size ≤ at' ∨ at' + data.size ≤ offset) :
    (M.write at' data).read offset size = M.read offset size :=
  read_congr fun j hj => by
    simp only [write]
    rw [ite_eq_right (by omega)]

/-- Bytes written are read back. -/
theorem read_write_self (M : Memory) (at' : Nat) (data : ByteArray) :
    (M.write at' data).read at' data.size = data := by
  apply ByteArray.ext
  apply Array.ext
  · exact Array.size_ofFn
  · intro j hj hd
    simp only [read, write, Array.getElem_ofFn]
    have inside : at' ≤ at' + j ∧ at' + j < at' + data.size := ⟨Nat.le_add_right _ _,
      Nat.add_lt_add_left hd _⟩
    rw [ite_eq_left inside, Nat.add_sub_cancel_left, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hd]
    rfl

/-- Writing what memory holds leaves it. -/
theorem write_read (M : Memory) (offset size : Nat) : M.write offset (M.read offset size) = M := by
  funext i
  simp only [write, size_read]
  split
  · rw [getD_read M (by omega)]
    congr 1
    omega
  · rfl

/-- Equality of complete word sequences implies equality of the bytes
to hash, even when the two buffers start at different addresses. -/
theorem read_words {M M' : Memory} (a b count : Nat)
    (agree : ∀ i < count, M.read (a + 32 * i) 32 = M'.read (b + 32 * i) 32) :
    M.read a (32 * count) = M'.read b (32 * count) := by
  simp only [read]
  congr 2
  funext j
  have byte := congrArg (fun data : ByteArray => data.data.getD (j.val % 32) 0)
    (agree (j.val / 32) (by omega))
  simp only [getD_read _ (Nat.mod_lt j.val (by decide : 0 < 32))] at byte
  simpa only [Nat.add_assoc, Nat.div_add_mod] using byte

end Omegyu.Ir.Memory
