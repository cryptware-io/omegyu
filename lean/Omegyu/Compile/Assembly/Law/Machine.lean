import Omegyu.Compile.Assembly.Cost
import Omegyu.Evm.Law.Bounds.Memory
import Omegyu.Ir.Law.Memory.Bytes
import Omegyu.Logic.Bytes

/-!
# Laws of the machine's plans

What the walk of the checker assumes of `Op.plan`, each a fact of the
machine (`Omegyu/Evm/Machine.lean`) that belongs beside its other laws:
an operation leaves as many words as `stackEffect` says (`plan_leaves`),
a child frame always leaves one (`plan_call`), a halting operation
halts (`halting_halts`), a `RETURN` of no bytes is a `STOP`
(`return_empty`), and a word stored to memory loads back unchanged, the
memory untouched (`mload_written`).

Mutations of what the walk reads of `Omegyu/Compile/Assembly/Cost.lean`,
each made, seen to be rejected here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| `stackEffect` of `MLOAD` leaves no word | `plan_leaves` |
| `halting` holds of `SSTORE` | `halting_halts` |
-/

namespace Omegyu.Evm

open Omegyu.Compile.Assembly (stackEffect halting)

theorem Limits.allows_unbounded (r : Nat × Nat) : Limits.unbounded.allows r = true := by
  simp [Limits.allows, Limits.unbounded]

theorem Limits.perform_unbounded (rs : List (Nat × Nat)) (e : Unit → Effect) :
    Limits.unbounded.perform (.reach rs e) = e () := by
  simp [Limits.perform, Limits.allows_unbounded]

/-- An operation leaves as many words as `stackEffect` says. -/
theorem plan_leaves {o : Op} {msg : Message} {block : Block} {s : Scene} {ws : List U256}
    {leaves : List U256} {s' : Scene} (len : ws.length = o.takes)
    (h : Limits.unbounded.perform (o.plan msg block s ws) = .next leaves s') :
    leaves.length = (stackEffect o).2 := by
  cases o <;>
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, ws⟩⟩⟩⟩⟩⟩⟩ <;>
  simp [Op.takes] at len <;>
  simp [Op.plan, Effect.call, Effect.create, Limits.perform, stackEffect] at h ⊢ <;>
  (try split at h) <;> (try split at h) <;> grind

/-- Only an operation that leaves a word calls. -/
theorem plan_call {o : Op} {msg : Message} {block : Block} {s : Scene} {ws : List U256}
    {msg' : Message} {w : World} {resume : Outcome → World → U256 × Scene} (len : ws.length = o.takes)
    (h : Limits.unbounded.perform (o.plan msg block s ws) = .invoke msg' w resume) :
    (stackEffect o).2 = 1 := by
  cases o <;>
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, ws⟩⟩⟩⟩⟩⟩⟩ <;>
  simp [Op.takes] at len <;>
  simp [Op.plan, Effect.call, Effect.create, Limits.perform, stackEffect] at h ⊢ <;>
  (try split at h) <;> (try split at h) <;> grind

/-- A halting operation halts. -/
theorem halting_halts {o : Op} (halts : halting o = true) (msg : Message) (block : Block)
    (s : Scene) {ws : List U256} (len : ws.length = o.takes) :
    ∃ out, Limits.unbounded.perform (o.plan msg block s ws) = .halt out := by
  cases o <;> simp [halting] at halts <;>
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, ws⟩⟩⟩ <;>
  simp [Op.takes] at len <;>
  simp [Op.plan, Limits.perform, Limits.allows_unbounded]

/-! ## Memory -/

/-- Nothing read is no bytes. -/
theorem slicePadded_zero (b : ByteArray) (s : Nat) : ByteArray.slicePadded b s 0 = .empty := by
  apply ByteArray.ext
  rw [slicePadded_data]
  rfl

theorem stop_plan (msg : Message) (block : Block) (s : Scene) :
    Limits.unbounded.perform (Op.stop.plan msg block s []) = .halt (.returned .empty) := rfl

/-- A `RETURN` of no bytes returns nothing, as `STOP` does. -/
theorem return_empty (msg : Message) (block : Block) (s : Scene) (offset : U256) :
    Limits.unbounded.perform (Op.return.plan msg block s [offset, 0]) =
      .halt (.returned .empty) := by
  simp [Op.plan, Limits.perform_unbounded, Memory.range, Memory.read, slicePadded_zero]

/-- Memory touched covers the access. -/
theorem Memory.touch_covers (m : Memory) (offset size : Nat) (h : size ≠ 0) :
    (offset + size + 31) / 32 * 32 ≤ (m.touch offset size).bytes.data.size := by
  rw [ByteArray.size_data, Memory.size_touch]
  simp only [Gas.Memory.grow, Gas.words, h, ↓reduceIte]
  exact Nat.le_max_right _ _

/-- A write of a word: the memory touched, with the word in place. -/
theorem Memory.write_word (m : Memory) (offset : Nat) (x : U256) :
    (m.write offset x.toBytes).bytes.data =
      (m.touch offset 32).bytes.data.extract 0 offset ++ x.toBytes.data ++
        (m.touch offset 32).bytes.data.extract (offset + 32) := by
  have size : x.toBytes.size = 32 := U256.size_toBytes x
  have dsize : x.toBytes.data.size = 32 := by rw [ByteArray.size_data]; exact size
  show (x.toBytes.copySlice 0 (m.touch offset x.toBytes.size).bytes offset
    x.toBytes.size).data = _
  rw [size]
  simp only [ByteArray.copySlice, dsize, Nat.sub_zero, Nat.min_self, Nat.zero_add]
  rw [show x.toBytes.data.extract 0 32 = x.toBytes.data by rw [← dsize]; exact Array.extract_size]

theorem Memory.size_write_word (m : Memory) (offset : Nat) (x : U256) :
    (m.write offset x.toBytes).bytes.data.size = (m.touch offset 32).bytes.data.size := by
  rw [ByteArray.size_data, ByteArray.size_data, Memory.size_write, U256.size_toBytes,
    Memory.size_touch]

/-- Memory holding a word written is not grown by a load of it. -/
theorem Memory.touch_write_word (m : Memory) (offset : Nat) (x : U256) :
    (m.write offset x.toBytes).touch offset 32 = m.write offset x.toBytes := by
  have covers := Memory.touch_covers m offset 32 (by decide)
  unfold Memory.touch
  simp only [show (32 : Nat) ≠ 0 by decide, ite_false]
  rw [ite_eq_left_iff.mpr]
  intro far
  exfalso
  apply far
  rw [← ByteArray.size_data, Memory.size_write_word]
  exact covers

/-- A word written to memory reads back. -/
theorem Memory.read_write_word (m : Memory) (offset : Nat) (x : U256) :
    (m.write offset x.toBytes).read offset 32 = x.toBytes := by
  have covers := Memory.touch_covers m offset 32 (by decide)
  have dsize : x.toBytes.data.size = 32 := by rw [ByteArray.size_data]; exact U256.size_toBytes x
  have left : ((m.touch offset 32).bytes.data.extract 0 offset).size = offset := by
    simp only [Array.size_extract]
    omega
  apply ByteArray.ext
  simp only [Memory.read, slicePadded_data]
  apply Array.ext
  · simp [dsize]
  · intro i hi _
    simp only [List.size_toArray, List.length_map, List.length_range'] at hi
    have inside : offset + i < (m.write offset x.toBytes).bytes.size := by
      rw [← ByteArray.size_data, Memory.size_write_word]
      omega
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range', Nat.zero_add,
      Nat.one_mul, inside, dite_true, ByteArray.getElem_eq_getElem_data, Memory.write_word,
      Array.getElem_append, left, dsize, Array.size_append]
    simp [hi, show ¬ offset + i < offset by omega]

/-- A load of the word the last effect stored at the same offset is that
word, the memory unchanged. -/
theorem mload_written {s : Scene} {m : Memory} {a x : U256}
    (stored : s.memory = m.write a.toNat x.toBytes) (msg : Message) (block : Block) :
    Limits.unbounded.perform (Op.mload.plan msg block s [a]) = .next [x] s := by
  simp only [Op.plan, Limits.perform_unbounded, Memory.range, show (32 : U256) ≠ 0 by decide,
    ite_false]
  rw [stored, Memory.read_write_word, U256.ofBytes_toBytes, Memory.touch_write_word, ← stored]

/-- A store of a word writes it at the offset. -/
theorem mstore_plan (s : Scene) (a x : U256) (msg : Message) (block : Block) :
    Limits.unbounded.perform (Op.mstore.plan msg block s [a, x]) =
      .next [] { s with memory := s.memory.write a.toNat x.toBytes } := by
  simp [Op.plan, Limits.perform_unbounded, Memory.range]

end Omegyu.Evm
