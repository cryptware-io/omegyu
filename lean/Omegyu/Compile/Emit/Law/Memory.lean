import Omegyu.Evm.Law.Reads
import Omegyu.Ir.Law.Memory.Bytes
import Omegyu.Logic.Bytes

/-!
# The machine's memory as intermediate code's

The machine's memory is bytes that grow as they are touched; intermediate
code's is a byte at every address.  Read as a function, zero past its end
(`Memory.view`), the machine's memory reads as intermediate code's reads
(`read_view`), is written as it is written (`view_write`), and does not
change when touched (`view_touch`).  Bytes read beyond the end of call data
or code are intermediate code's `padded` bytes (`slicePadded_eq_padded`).

These are laws of `Evm/Machine.lean` and `Ir/Semantics.lean` alone, which
`Omegyu/Evm/Law/` could hold.

Mutations of `Evm/Machine.lean`, each made, seen to be rejected here and
undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `write` copies one byte fewer | `view_write` |
| `touch` grows the memory with ones | `view_touch` |
-/

namespace Omegyu.Evm

/-- The bytes a slice reads are intermediate code's padded bytes. -/
theorem slicePadded_eq_padded (b : ByteArray) (s n : Nat) :
    ByteArray.slicePadded b s n = Ir.padded b s n := by
  rw [slicePadded_data]
  apply ByteArray.ext
  apply Array.ext
  · simp [Ir.padded]
  · intro j h₁ h₂
    simp only [Ir.padded, Array.getElem_ofFn, List.getElem_toArray, List.getElem_map,
      List.getElem_range', Nat.zero_add, Array.getD_eq_getD_getElem?]
    simp only [Nat.one_mul]
    split
    · rename_i lt
      rw [Array.getElem?_eq_getElem (show s + j < b.data.size from lt)]
      rfl
    · rename_i ge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt ge)]
      rfl

/-- The bytes of memory as a function, zero past its end. -/
def Memory.view (m : Memory) : Ir.Memory := fun j => m.bytes.data.getD j 0

/-- Memory reads as its bytes read. -/
theorem Memory.read_view (m : Memory) (o n : Nat) : m.read o n = m.view.read o n := by
  simp only [Memory.read, slicePadded_eq_padded, Ir.padded, Ir.Memory.read, Memory.view]

theorem Memory.view_touch (m : Memory) (o n : Nat) : (m.touch o n).view = m.view :=
  funext (Memory.getD_touch m o n)

theorem Memory.view_write (m : Memory) (o : Nat) (d : ByteArray) :
    (m.write o d).view = m.view.write o d :=
  funext (Memory.getD_write m o d)

end Omegyu.Evm
