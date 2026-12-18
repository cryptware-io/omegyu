import Omegyu.Evm.Law.Bounds.Memory

/-! # Padded reads through memory expansion and copies -/

namespace Omegyu.Evm

private theorem zero_tail (b : ByteArray) (i : Nat) :
    (if h : i < b.size then b[i] else 0) = b.data.getD i 0 := by
  rw [Array.getD_eq_getD_getElem?]
  split
  · rename_i ok
    rw [Array.getElem?_eq_getElem (show i < b.data.size from ok)]; rfl
  · rename_i past
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt past)]; rfl

private theorem padded_word {x y : ByteArray} {a b n : Nat}
    (same : ∀ i < n, x.data.getD (a + i) 0 = y.data.getD (b + i) 0) :
    ByteArray.slicePadded x a n = ByteArray.slicePadded y b n := by
  rw [slicePadded_data, slicePadded_data]
  apply ByteArray.ext
  apply Array.ext
  · simp
  · intro i hi _
    simp only [List.size_toArray, List.length_map, List.length_range'] at hi
    specialize same i hi
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range', Nat.zero_add,
      Nat.one_mul, zero_tail]
    exact same

theorem Memory.read_touch (m : Memory) (o n a k : Nat) :
    (m.touch o n).read a k = m.read a k := by
  apply padded_word
  intro i _
  unfold touch
  split
  · rfl
  dsimp only
  split
  · rfl
  simp only [ByteArray.data_append, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split
  · rfl
  · rename_i ge
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt ge), Array.getElem?_replicate]
    split <;> rfl

/-- A complete subrange of a copy reads back the corresponding part
of the source, even when the copy extends beyond the source. -/
theorem Memory.read_copy (m : Memory) (source : ByteArray) {dst src count a n : Nat}
    (start : dst ≤ a) (fits : a + n ≤ dst + count) :
    (m.write dst (ByteArray.slicePadded source src count)).read a n =
      ByteArray.slicePadded source (src + (a - dst)) n := by
  apply padded_word
  intro i hi
  have room : dst + count ≤ (m.touch dst count).bytes.data.size := by
    rw [ByteArray.size_data, size_touch]
    simp only [Gas.Memory.grow, show count ≠ 0 by omega, ↓reduceIte, Gas.words]
    omega
  have left : ((m.touch dst count).bytes.data.extract 0 dst).size = dst := by
    simp only [Array.size_extract]; omega
  have size : (ByteArray.slicePadded source src count).data.size = count :=
    slicePadded_size _ _ _
  simp only [Memory.write, ByteArray.copySlice, slicePadded_size, size, Nat.min_self, Nat.sub_zero,
    Nat.zero_add, Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.size_append, left,
    Array.size_extract]
  simp only [show a + i < dst + count by omega, show ¬a + i < dst by omega, ↓reduceIte]
  rw [Array.getElem?_extract]
  have pos : a + i - dst < count := by omega
  simp only [size, Nat.min_self, Nat.sub_zero, pos, ↓reduceIte, Nat.zero_add]
  rw [Array.getElem?_eq_getElem (show a + i - dst <
    (ByteArray.slicePadded source src count).data.size by omega)]
  simp only [slicePadded_data, List.getElem_toArray, List.getElem_map, List.getElem_range',
    Nat.zero_add, Nat.one_mul, Option.getD_some, zero_tail]
  rw [show src + (a + i - dst) = src + (a - dst) + i by omega,
    Array.getD_eq_getD_getElem?]

/-- Touching memory changes none of its bytes. -/
theorem Memory.getD_touch (m : Memory) (o n j : Nat) :
    (m.touch o n).bytes.data.getD j 0 = m.bytes.data.getD j 0 := by
  simp only [Memory.touch]
  split
  · rfl
  · split
    · rfl
    · simp only [ByteArray.data_append, Array.getD_eq_getD_getElem?,
        Array.getElem?_append]
      split
      · rfl
      · rename_i ge
        rw [Array.getElem?_eq_none (by omega : m.bytes.data.size ≤ j)]
        simp only [Array.getElem?_replicate]
        split <;> rfl

/-- Memory touched covers the bytes touched. -/
theorem Memory.touch_size (m : Memory) (o n : Nat) (h : n ≠ 0) :
    o + n ≤ (m.touch o n).bytes.size := by
  rw [Memory.size_touch]
  simp only [Gas.Memory.grow, Gas.words, h, ↓reduceIte]
  omega

theorem Memory.getD_write (m : Memory) (o : Nat) (d : ByteArray) (j : Nat) :
    (m.write o d).bytes.data.getD j 0 =
      if o ≤ j ∧ j < o + d.size then d.data.getD (j - o) 0 else m.bytes.data.getD j 0 := by
  have touched := Memory.getD_touch m o d.size j
  have covers : d.size ≠ 0 → o + d.size ≤ (m.touch o d.size).bytes.size :=
    Memory.touch_size m o d.size
  simp only [Memory.write, ByteArray.copySlice]
  generalize m.touch o d.size = t at touched covers
  rw [← touched]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.size_append,
    Array.size_extract, Array.getElem?_extract, Nat.zero_add, Nat.sub_zero, Nat.min_self]
  simp only [ByteArray.size] at covers ⊢
  have room : d.data.size = 0 ∨ o + d.data.size ≤ t.bytes.data.size := by
    by_cases hd : d.data.size = 0
    · exact .inl hd
    · exact .inr (covers hd)
  repeat' split
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 2; omega)
    | (rw [Array.getElem?_eq_none (by omega)])
    | (rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)])

theorem Memory.read_apart (m : Memory) {o i n : Nat} {d : ByteArray}
    (safe : d.size = 0 ∨ i + n ≤ o ∨ o + d.size ≤ i) :
    (m.write o d).read i n = m.read i n := by
  apply padded_word
  intro j hj
  rw [getD_write, ite_eq_right (by omega)]

theorem Memory.read_written (m : Memory) (o : Nat) (d : ByteArray) :
    (m.write o d).read o d.size = d := by
  unfold read
  rw [slicePadded_data]
  apply ByteArray.ext
  apply Array.ext
  · simp
  · intro i _ hi
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range',
      Nat.zero_add, Nat.one_mul, zero_tail, getD_write]
    have inside : i < d.size := hi
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hi]
    rfl

end Omegyu.Evm
