import Omegyu.Lang.Ty

/-!
# Bytes in words

A word has 32 bytes in big-endian order. Reading them recovers the
word. The array and list representations agree, and packing followed
by unpacking preserves the payload before any padding.

In copies of the conversions, emitting 31 bytes broke `toBytes_eq`
behind `U256.size_toBytes`, reversing their order broke `loop_digits`,
and reading in base 255 broke `U256.ofBytes_toBytes`. The unchanged
definitions and proofs checked.
-/

namespace Omegyu

namespace Bytes

@[simp] theorem length_pack (bs : List UInt8) : (pack bs).length = (bs.length + 31) / 32 := by
  simp [pack]

private theorem foldl_digits (acc : Nat) (ds : List UInt8) :
    List.foldl (fun n b => n * 256 + b.toNat) acc ds = acc * 256 ^ ds.length + toNat ds := by
  induction ds generalizing acc with
  | nil => simp [toNat]
  | cons b ds ih =>
    simp only [toNat, List.foldl_cons] at ih ⊢
    rw [ih, ih (0 * 256 + b.toNat), List.length_cons, Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc,
      Nat.mul_comm 256]

/-- The first byte is the most significant digit. -/
theorem toNat_cons (b : UInt8) (ds : List UInt8) :
    toNat (b :: ds) = b.toNat * 256 ^ ds.length + toNat ds := by
  show List.foldl _ 0 (b :: ds) = _
  rw [List.foldl_cons, foldl_digits, Nat.zero_mul, Nat.zero_add]

/-- A byte string denotes a number of as many base-256 digits as it has bytes. -/
theorem toNat_lt (ds : List UInt8) : toNat ds < 256 ^ ds.length := by
  induction ds with
  | nil => simp [toNat]
  | cons b ds ih =>
    have hb : b.toNat + 1 ≤ 256 := b.toNat_lt
    rw [toNat_cons, List.length_cons, Nat.pow_succ]
    calc b.toNat * 256 ^ ds.length + toNat ds
        < b.toNat * 256 ^ ds.length + 256 ^ ds.length := Nat.add_lt_add_left ih _
      _ = (b.toNat + 1) * 256 ^ ds.length := by rw [Nat.add_one_mul]
      _ ≤ 256 * 256 ^ ds.length := Nat.mul_le_mul_right _ hb
      _ = 256 ^ ds.length * 256 := Nat.mul_comm _ _

/-- The base-256 digit of the number a byte string denotes at the place of
a byte is that byte. -/
theorem toNat_digit (ds : List UInt8) (i : Nat) (h : i < ds.length) :
    toNat ds / 256 ^ (ds.length - 1 - i) % 256 = ds[i].toNat := by
  induction ds generalizing i with
  | nil => simp at h
  | cons b ds ih =>
    rw [toNat_cons]
    cases i with
    | zero =>
      have hp : 0 < 256 ^ ds.length := Nat.pow_pos (by decide)
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (toNat_lt ds), Nat.add_zero]
      exact Nat.mod_eq_of_lt b.toNat_lt
    | succ i =>
      have hi : i < ds.length := by simp at h; omega
      have hp : 0 < 256 ^ (ds.length - 1 - i) := Nat.pow_pos (by decide)
      have hpow : 256 ^ ds.length = 256 ^ (ds.length - 1 - i) * (256 * 256 ^ i) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ]
      rw [show ds.length - (i + 1) = ds.length - 1 - i by omega, hpow, Nat.mul_left_comm,
        Nat.mul_add_div hp, Nat.mul_left_comm, Nat.mul_add_mod]
      exact ih i hi

/-- The bytes of the word a 32-byte string denotes are that string. -/
theorem ofWord_ofNat_toNat (ds : List UInt8) (h : ds.length = 32) :
    ofWord (BitVec.ofNat 256 (toNat ds)) = ds := by
  have hlt : toNat ds < 2 ^ 256 := by
    have := toNat_lt ds
    rwa [h, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul] at this
  apply List.ext_getElem (by simp [ofWord, h])
  intro i hi _
  simp only [ofWord, ofWordAt, List.getElem_map, List.getElem_range, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt]
  have hi' : i < ds.length := by simp [ofWord] at hi; omega
  rw [show 31 - i = ds.length - 1 - i by omega, toNat_digit ds i hi', UInt8.ofNat_toNat]

/-- The bytes of the word of a byte string are its first 32 bytes, zeros
standing in for those missing. -/
theorem ofWord_toWord (bs : List UInt8) :
    ofWord (toWord bs) = (List.range 32).map fun i => bs.getD i 0 :=
  ofWord_ofNat_toNat _ (by simp)

private theorem flatMap_range_blocks {β : Type} (c n : Nat) (f : Nat → β) :
    (List.range n).flatMap (fun k => (List.range c).map fun i => f (c * k + i)) =
      (List.range (c * n)).map f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.mul_succ,
      List.range_add, List.map_append, List.map_map]
    rfl

/-- The bytes of the words a byte string is packed in start with the byte
string; what follows is the padding of the last word. -/
theorem take_unpack_pack (bs : List UInt8) : (unpack (pack bs)).take bs.length = bs := by
  have hblock : ∀ k, ofWord (toWord (bs.drop (32 * k))) =
      (List.range 32).map fun i => bs.getD (32 * k + i) 0 := by
    intro k
    rw [ofWord_toWord]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [unpack, pack, List.flatMap_map]
  simp only [hblock]
  rw [flatMap_range_blocks 32 _ (fun j => bs.getD j 0), ← List.map_take, List.take_range,
    Nat.min_eq_left (by omega)]
  apply List.ext_getElem (by simp)
  intro j _ hj
  simp [List.getElem?_eq_getElem hj]

end Bytes

/-- The byte of a word at an index, the most significant first. -/
private def digit (w : U256) (i : Nat) : UInt8 := UInt8.ofNat (w.toNat >>> (8 * (31 - i)))

private theorem foldl_push (f : Nat → UInt8) (n s : Nat) (b : ByteArray) :
    (List.range' s n).foldl (fun acc i => acc.push (f i)) b =
      ⟨b.data ++ ((List.range' s n).map f).toArray⟩ := by
  induction n generalizing s b with
  | zero => apply ByteArray.ext; simp
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, ih]
    apply ByteArray.ext
    simp [ByteArray.data_push]

private theorem toBytes_eq (w : U256) :
    w.toBytes = ⟨((List.range' 0 32).map (digit w)).toArray⟩ := by
  unfold U256.toBytes
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  rw [show (Std.Legacy.Range.size [:32]) = 32 from rfl]
  exact (foldl_push (digit w) 32 0 _).trans
    (ByteArray.ext (by simp [ByteArray.emptyWithCapacity]; rfl))

/-- A word has 32 bytes. -/
theorem U256.size_toBytes (w : U256) : w.toBytes.size = 32 := by
  rw [toBytes_eq]; simp [ByteArray.size]

private theorem getElem_toBytes (w : U256) (j : Nat) (h : j < w.toBytes.size) :
    w.toBytes[j] = digit w j := by
  simp only [toBytes_eq] at h ⊢
  simp [ByteArray.getElem_eq_getElem_data]

private theorem loop_digits (w : U256) (h : 32 ≤ w.toBytes.size) :
    ∀ i j, i + j = 32 →
      ByteArray.foldlM.loop (m := Id) (fun n b => pure (n * 256 + b.toNat)) w.toBytes 32 h i j
        (w.toNat >>> (8 * (32 - j))) = w.toNat := by
  intro i
  induction i with
  | zero =>
    intro j hj
    rw [ByteArray.foldlM.loop.eq_1]
    simp [show j = 32 by omega]
    rfl
  | succ i ih =>
    intro j hj
    rw [ByteArray.foldlM.loop.eq_1, dite_eq_left (by omega)]
    -- The bytes read so far, shifted by one, and the next are the bytes one further.
    have step : w.toNat >>> (8 * (32 - j)) * 256 + (w.toBytes[j]'(by omega)).toNat =
        w.toNat >>> (8 * (32 - (j + 1))) := by
      rw [getElem_toBytes, digit, UInt8.toNat_ofNat', show 8 * (32 - j) = 8 * (31 - j) + 8 by omega,
        show 8 * (32 - (j + 1)) = 8 * (31 - j) by omega, Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow _ 8]
      exact Nat.div_add_mod' _ _
    simp only [bind, pure]
    rw [step]
    exact ih (j + 1) (by omega)

/-- A word is the word its bytes denote. -/
theorem U256.ofBytes_toBytes (w : U256) : U256.ofBytes w.toBytes = w := by
  have top : w.toNat >>> (8 * (32 - 0)) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt w.isLt
  have whole := loop_digits w (Nat.le_of_eq (U256.size_toBytes w).symm) 32 0 rfl
  rw [top] at whole
  simp only [U256.ofBytes, ByteArray.foldl, ByteArray.foldlM, U256.size_toBytes]
  rw [dite_eq_left_of_eq_true (eq_true (Nat.le_refl 32))]
  simp only [Nat.sub_zero, Id.run]
  rw [whole]
  simp

/-- The loop of `ByteArray.foldl` over the whole array, from index `j` on,
is the fold of the list of the bytes from there. -/
private theorem foldl_loop {β : Type} (f : β → UInt8 → β) (b : ByteArray) :
    ∀ i j acc, i + j = b.size →
      ByteArray.foldlM.loop (m := Id) (fun x y => pure (f x y)) b b.size (Nat.le_refl _) i j acc =
        (b.data.toList.drop j).foldl f acc := by
  have length : b.data.toList.length = b.size := Array.length_toList
  intro i
  induction i with
  | zero =>
    intro j acc hj
    rw [ByteArray.foldlM.loop.eq_1, dite_eq_right (by omega),
      List.drop_of_length_le (by omega)]
    rfl
  | succ i ih =>
    intro j acc hj
    rw [ByteArray.foldlM.loop.eq_1, dite_eq_left (by omega),
      List.drop_eq_getElem_cons (by omega), List.foldl_cons]
    exact (ih (j + 1) _ (by omega)).trans (by simp [ByteArray.getElem_eq_getElem_data]; rfl)

/-- A word read from bytes is the number they denote. -/
theorem U256.ofBytes_eq (b : ByteArray) :
    U256.ofBytes b = BitVec.ofNat 256 (Bytes.toNat b.data.toList) := by
  simp only [U256.ofBytes, ByteArray.foldl, ByteArray.foldlM]
  rw [dite_eq_left (Nat.le_refl _)]
  simp only [Nat.sub_zero, Id.run]
  rw [foldl_loop _ b b.size 0 0 (by omega)]
  rfl

/-- The bytes of a word, as a list. -/
theorem U256.toList_toBytes (w : U256) : w.toBytes.data.toList = Bytes.ofWord w := by
  have length : w.toBytes.data.toList.length = 32 :=
    Array.length_toList.trans (U256.size_toBytes w)
  have back := U256.ofBytes_toBytes w
  rw [U256.ofBytes_eq] at back
  calc w.toBytes.data.toList
      = Bytes.ofWord (BitVec.ofNat 256 (Bytes.toNat w.toBytes.data.toList)) :=
        (Bytes.ofWord_ofNat_toNat _ length).symm
    _ = Bytes.ofWord w := by rw [back]

/-- A word is the number its bytes denote. -/
theorem Bytes.ofNat_toNat_ofWord (w : U256) :
    BitVec.ofNat 256 (Bytes.toNat (Bytes.ofWord w)) = w := by
  rw [← U256.toList_toBytes, ← U256.ofBytes_eq, U256.ofBytes_toBytes]

/-- A word is read from 32 bytes that start with its bytes. -/
theorem Bytes.toWord_ofWord_append (w : U256) (rest : List UInt8) :
    Bytes.toWord (Bytes.ofWord w ++ rest) = w := by
  have length : (Bytes.ofWord w).length = 32 := by simp [Bytes.ofWord]
  have first :
      ((List.range 32).map fun i => (Bytes.ofWord w ++ rest).getD i 0) = Bytes.ofWord w := by
    apply List.ext_getElem (by simp [length])
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp [List.getElem?_append_left (show i < (Bytes.ofWord w).length by omega),
      List.getElem?_eq_getElem (show i < (Bytes.ofWord w).length by omega)]
  rw [Bytes.toWord, first, Bytes.ofNat_toNat_ofWord]

/-- Some words are 32 bytes each. -/
theorem Bytes.length_unpack (ws : List U256) : (Bytes.unpack ws).length = 32 * ws.length := by
  induction ws with
  | nil => simp [Bytes.unpack]
  | cons w ws ih =>
    simp only [Bytes.unpack, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    simp [Bytes.ofWord, ih]
    omega

/-- The bytes of words from the `k`th on are the bytes from `32 * k` on. -/
theorem Bytes.drop_unpack (ws : List U256) (k : Nat) :
    (Bytes.unpack ws).drop (32 * k) = Bytes.unpack (ws.drop k) := by
  induction ws generalizing k with
  | nil => simp [Bytes.unpack]
  | cons w ws ih =>
    cases k with
    | zero => simp
    | succ k =>
      have length : (Bytes.ofWord w).length = 32 := by simp [Bytes.ofWord]
      simp only [Bytes.unpack, List.flatMap_cons, List.drop_succ_cons] at ih ⊢
      rw [show 32 * (k + 1) = 32 + 32 * k by omega, ← List.drop_drop, List.drop_left' length,
        ih]

end Omegyu
