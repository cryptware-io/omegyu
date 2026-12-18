import Omegyu.Logic.Bytes

/-!
# Network order integers

The encoding retains leading zeros, and denotes the original integer at
every byte-aligned width. The memory representation fills only the high
bytes of a word and leaves the remaining bytes zero.

In isolated copies, dropping one fewer byte failed `length_bigEndian`,
incrementing the word failed `toNat_bigEndian`, and reversing the shift
in the consumer failed `packBE_sat`. The original proofs checked.
-/

namespace Omegyu.Bytes

theorem toNat_append (xs ys : List UInt8) :
    toNat (xs ++ ys) = toNat xs * 256 ^ ys.length + toNat ys := by
  induction xs with
  | nil => simp [toNat]
  | cons x xs ih =>
    rw [List.cons_append, toNat_cons, toNat_cons, ih, List.length_append,
      Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem toNat_ofWord (w : U256) : toNat (ofWord w) = w.toNat := by
  have h : toNat (ofWord w) < 2 ^ 256 := by
    have t := toNat_lt (ofWord w)
    simpa [ofWord] using t
  exact (Nat.mod_eq_of_lt h).symm.trans (congrArg BitVec.toNat (ofNat_toNat_ofWord w))

variable {n : Fin 257}

@[simp] theorem bigEndian_word (x : U256) :
    Bytes.bigEndian (n := ⟨256, by decide⟩) x rfl = Bytes.ofWord x := by
  change (Bytes.ofWord (x.setWidth 256)).drop 0 = _
  rw [List.drop_zero, BitVec.setWidth_eq]

@[simp] theorem length_bigEndian (x : BitVec n.val) (whole : n.val % 8 = 0) :
    (bigEndian x whole).length = n.val / 8 := by
  simp only [bigEndian, List.length_drop, ofWord, List.length_map, List.length_range]
  omega

theorem toNat_bigEndian (x : BitVec n.val) (whole : n.val % 8 = 0) :
    toNat (bigEndian x whole) = x.toNat := by
  let xs := ofWord (x.setWidth 256)
  let ys := xs.take (32 - n.val / 8)
  have join : ys ++ bigEndian x whole = xs := List.take_append_drop _ _
  have size : 256 ^ (bigEndian x whole).length = 2 ^ n.val := by
    rw [length_bigEndian, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul,
      show 8 * (n.val / 8) = n.val by omega]
  have h := congrArg toNat join
  unfold xs at h
  rw [toNat_append, size, toNat_ofWord, BitVec.toNat_setWidth_of_le (by omega)] at h
  have lt := toNat_lt (bigEndian x whole)
  rw [size] at lt
  have eq := congrArg (· % 2 ^ n.val) h
  simpa only [Nat.mul_comm (toNat ys), Nat.mul_add_mod, Nat.mod_eq_of_lt lt,
    Nat.mod_eq_of_lt x.isLt] using eq

theorem toWord_short (bs : List UInt8) (short : bs.length ≤ 32) :
    toWord bs = BitVec.ofNat 256 (toNat bs * 256 ^ (32 - bs.length)) := by
  have pad : (List.range 32).map (fun i => bs.getD i 0) =
      bs ++ List.replicate (32 - bs.length) 0 := by
    apply List.ext_getElem (by simp; omega)
    intro i _ _
    by_cases h : i < bs.length
    · simp [List.getElem_append_left h, List.getElem?_eq_getElem h]
    · simp [List.getElem_append_right (Nat.le_of_not_gt h),
        List.getElem?_eq_none (Nat.le_of_not_gt h)]
  have zero : ∀ k, toNat (List.replicate k 0) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, toNat_cons, ih]
  rw [toWord, pad, toNat_append, zero, Nat.add_zero, List.length_replicate]

theorem pack_bigEndian (x : BitVec n.val) (whole : n.val % 8 = 0) (pos : n.val ≠ 0) :
    pack (bigEndian x whole) = [x.setWidth 256 <<< (256 - n.val)] := by
  have len := length_bigEndian x whole
  rw [pack, show ((bigEndian x whole).length + 31) / 32 = 1 by omega]
  change [toWord ((bigEndian x whole).drop 0)] = _
  rw [List.drop_zero, toWord_short _ (by omega), toNat_bigEndian, len]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by omega),
    show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.shiftLeft_eq,
    show 8 * (32 - n.val / 8) = 256 - n.val by omega]

theorem pack_ofWord (word : U256) : Bytes.pack (Bytes.ofWord word) = [word] := by
  rw [Bytes.pack, show (Bytes.ofWord word).length = 32 by simp [Bytes.ofWord]]
  change [Bytes.toWord ((Bytes.ofWord word).drop 0)] = _
  simpa using (Bytes.toWord_ofWord_append word [])

end Omegyu.Bytes
