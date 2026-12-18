import Omegyu.Evm.Law.Machine
import Omegyu.Evm.Gas.Memory

/-!
# Bounds on EVM memory and the operand stack

The access limit applies to the exclusive end of every nonempty
interval. The backing memory grows to a whole number of words.
-/

namespace Omegyu.Evm

/-- Bytes pushed one by one. -/
theorem foldl_push_bytes (f : Nat → UInt8) (n s : Nat) (b : ByteArray) :
    (List.range' s n).foldl (fun acc i => acc.push (f i)) b =
      ⟨b.data ++ ((List.range' s n).map f).toArray⟩ := by
  induction n generalizing s b with
  | zero => apply ByteArray.ext; simp
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, ih]
    apply ByteArray.ext
    simp [ByteArray.data_push]

/-- The bytes of a word, the most significant first. -/
theorem toBytes_data (w : U256) :
    w.toBytes.data =
      ((List.range' 0 32).map fun i => UInt8.ofNat (w.toNat >>> (8 * (31 - i)))).toArray := by
  unfold U256.toBytes
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  rw [show (Std.Legacy.Range.size [:32]) = 32 from rfl, foldl_push_bytes]
  simp only [ByteArray.emptyWithCapacity]
  exact Array.empty_append

theorem slicePadded_data (b : ByteArray) (s n : Nat) :
    ByteArray.slicePadded b s n =
      ⟨((List.range' 0 n).map
        fun i => if h : s + i < b.size then b[s + i] else 0).toArray⟩ := by
  have fold := foldl_push_bytes (fun i => if h : s + i < b.size then b[s + i] else 0) n 0
    (ByteArray.emptyWithCapacity n)
  have empty : (ByteArray.emptyWithCapacity n).data = #[] := rfl
  rw [empty, Array.empty_append] at fold
  unfold ByteArray.slicePadded
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  rw [show Std.Legacy.Range.size [:n] = n from by simp [Std.Legacy.Range.size]]
  exact fold

theorem slicePadded_size (b : ByteArray) (s n : Nat) :
    (ByteArray.slicePadded b s n).size = n := by
  rw [slicePadded_data]
  simp only [ByteArray.size, List.size_toArray, List.length_map, List.length_range']

/-- Touching memory grows it to the rounded end exactly once. -/
theorem Memory.size_touch (m : Memory) (o n : Nat) :
    (m.touch o n).bytes.size = Gas.Memory.grow m.bytes.size (o, n) := by
  simp only [Memory.touch, Gas.Memory.grow, Gas.words]
  split
  · rfl
  split
  · omega
  rw [ByteArray.size_append]
  simp only [ByteArray.size, Array.size_replicate] at *
  omega

theorem Memory.size_write (m : Memory) (o : Nat) (data : ByteArray) :
    (m.write o data).bytes.size = Gas.Memory.grow m.bytes.size (o, data.size) := by
  have room : data.size ≠ 0 → o + data.size ≤ (m.touch o data.size).bytes.size := by
    intro nonempty
    rw [size_touch]
    simp only [Gas.Memory.grow, nonempty, ↓reduceIte, Gas.words]
    omega
  rw [← size_touch]
  unfold Memory.write
  generalize m.touch o data.size = t at room ⊢
  cases t
  simp only [ByteArray.copySlice, ByteArray.size, Array.size_append, Array.size_extract,
    Nat.sub_zero, Nat.zero_add, Nat.min_self] at room ⊢
  omega

theorem Scene.size_resumed (s : Scene) (o n : Nat) (data : ByteArray) (w : World) :
    (s.resumed o n data w).memory.bytes.size = Gas.Memory.grow s.memory.bytes.size (o, n) := by
  simp only [Scene.resumed, Memory.size_write, Memory.size_touch, ByteArray.size_extract,
    Gas.Memory.grow, Gas.words]
  split <;> split <;> omega

namespace Limits

variable {l : Limits}

/-- Requested byte ranges, including an arbitrary offset at length zero. -/
def Covers (l : Limits) (r : Nat × Nat) : Prop :=
  ∀ cap, l.memory = some cap → r.2 ≠ 0 → r.1 + r.2 ≤ cap

def Holds (l : Limits) (n : Nat) : Prop :=
  ∀ cap, l.stack = some cap → n ≤ cap

def Stores (l : Limits) (m : Memory) : Prop :=
  ∀ cap, l.memory = some cap → m.bytes.size ≤ (cap + 31) / 32 * 32

theorem allows_iff (l : Limits) (r : Nat × Nat) : l.allows r = true ↔ l.Covers r := by
  unfold allows Covers
  cases l.memory <;> simp <;> omega

theorem overflows_iff (l : Limits) (n : Nat) : l.overflows n = false ↔ l.Holds n := by
  unfold overflows Holds
  cases l.stack <;> simp

theorem Stores.expand {m t : Memory} {rs : List (Nat × Nat)} (h : l.Stores m)
    (room : ∀ r ∈ rs, l.Covers r) (size : t.bytes.size = Gas.Memory.expand m.bytes.size rs) :
    l.Stores t := by
  intro cap eq
  rw [size, Nat.mul_comm, Gas.Memory.expand_le]
  constructor
  · rw [Nat.mul_comm]; exact h cap eq
  · intro r mem pos
    have := room r mem cap eq pos
    omega

end Limits
end Omegyu.Evm
