import Omegyu.Ir.Law.Memory.Bytes
import Omegyu.Logic.Wire

/-!
# Bytes and memory

Facts about the intermediate code's memory and byte arrays alone, which the
proof of lowering uses: an access that ends below a guard misses its
cells, two writes one after the other are one write of both, and the bytes
of words are those of the first word then those of the rest.
-/

namespace Omegyu

theorem toList_append (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [ByteArray.data_append, Array.toList_append]

theorem ByteArray.ext_toList {a b : ByteArray} (same : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.toList_inj.mp same)

/-- The bytes of words: the first word's, then the others'. -/
theorem wordBytes_cons (w : U256) (ws : List U256) :
    wordBytes (w :: ws) = w.toBytes ++ wordBytes ws := by
  apply ByteArray.ext_toList
  rw [toList_append, toList_wordBytes, toList_wordBytes, U256.toList_toBytes]
  simp [Bytes.unpack]

theorem wordBytes_nil : wordBytes [] = .empty := rfl

theorem toList_extract (a : ByteArray) (i j : Nat) :
    (a.extract i j).data.toList = (a.data.toList.drop i).take (j - i) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

/-- The bytes of two arrays from inside the first: the rest of the first,
then the second. -/
theorem extract_append_after (a b : ByteArray) (i : Nat) (le : i ≤ a.size) :
    (a ++ b).extract i (a.size + b.size) = a.extract i a.size ++ b := by
  apply ByteArray.ext_toList
  have la : a.data.toList.length = a.size := by simp only [Array.length_toList, ByteArray.size_data]
  have lb : b.data.toList.length = b.size := by simp only [Array.length_toList, ByteArray.size_data]
  rw [toList_extract, toList_append, toList_append, toList_extract,
    List.drop_append_of_le_length (by omega)]
  rw [List.take_of_length_le (by simp only [List.length_append, List.length_drop]; omega),
    List.take_of_length_le (by simp only [List.length_drop]; omega)]

namespace Ir

/-- An access that ends at or below `lo` misses cells from `lo` on. -/
theorem Cells.hit_below {cells : Option Cells} {lo offset size : Nat}
    (guard : ∀ g, cells = some g → lo ≤ g.lo) (below : offset + size ≤ lo) :
    Cells.hit cells offset size = false := by
  cases cells with
  | none => rfl
  | some g =>
    have := guard g rfl
    simp only [Cells.hit, decide_eq_false_iff_not]
    omega

namespace Memory

/-- A write leaves a byte apart from it. -/
theorem write_apart (M : Memory) {offset i : Nat} {data : ByteArray}
    (apart : i < offset ∨ offset + data.size ≤ i) : M.write offset data i = M i := by
  simp only [write]
  rw [ite_eq_right (by omega)]

/-- No bytes written leave memory as it is. -/
theorem write_empty (M : Memory) (offset : Nat) : M.write offset .empty = M := by
  funext i
  exact write_apart M (by simp only [ByteArray.size_empty]; omega)

/-- Bytes written right after others are one write of both. -/
theorem write_append (M : Memory) (offset : Nat) (a b : ByteArray) :
    (M.write offset a).write (offset + a.size) b = M.write offset (a ++ b) := by
  funext i
  simp only [write, ByteArray.size_append]
  by_cases first : offset ≤ i ∧ i < offset + a.size
  · rw [ite_eq_right (by omega), ite_eq_left first, ite_eq_left (by omega),
      ByteArray.data_append, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_append_left (by simp only [ByteArray.size_data]; omega)]
  · by_cases second : offset + a.size ≤ i ∧ i < offset + a.size + b.size
    · rw [ite_eq_left second, ite_eq_left (by omega), ByteArray.data_append,
        Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_append_right (by simp only [ByteArray.size_data]; omega)]
      congr 2
      simp only [ByteArray.size_data]
      omega
    · rw [ite_eq_right second, ite_eq_right first, ite_eq_right (by omega)]

theorem toList_read (M : Memory) (offset size : Nat) :
    (M.read offset size).data.toList = List.ofFn fun i : Fin size => M (offset + i) := by
  simp only [read, Array.toList_ofFn]

/-- Bytes read from inside a write are those written there. -/
theorem read_write_within (M : Memory) (offset a k : Nat) (data : ByteArray)
    (inside : a + k ≤ data.size) :
    (M.write offset data).read (offset + a) k = data.extract a (a + k) := by
  apply ByteArray.ext_toList
  rw [toList_read, toList_extract]
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, List.length_drop, Array.length_toList,
      ByteArray.size_data]
    omega
  · intro i h₁ h₂
    simp only [List.length_ofFn] at h₁
    rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, Array.getElem_toList]
    simp only [write]
    have idx : offset + a + i - offset = a + i := by omega
    rw [ite_eq_left (by omega), idx, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by simp only [ByteArray.size_data] at *; omega)]
    rfl

/-- Memories that agree from `lo` on read the same word there. -/
theorem loadWord_congr {M M' : Memory} {lo p : Nat} (agree : ∀ i, lo ≤ i → M i = M' i)
    (above : lo ≤ p) : M.loadWord p = M'.loadWord p := by
  simp only [loadWord]
  rw [read_congr fun j _ => agree _ (by omega)]

end Memory
end Ir

theorem Bytes.toNat_append (a b : List UInt8) :
    Bytes.toNat (a ++ b) = Bytes.toNat a * 256 ^ b.length + Bytes.toNat b := by
  induction a with
  | nil => simp [Bytes.toNat]
  | cons x a ih =>
    rw [List.cons_append, Bytes.toNat_cons, Bytes.toNat_cons, ih, List.length_append,
      Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- The word of the first four bytes of call data of four bytes or more:
the selector the dispatcher compares. -/
theorem selected_bytes (data : ByteArray) (long : 4 ≤ data.size) :
    U256.ofBytes (Ir.padded data 0 32) >>> 224 = U256.ofBytes (data.extract 0 4) := by
  have whole : (Ir.padded data 0 32).data.toList =
      (data.extract 0 4).data.toList ++
        List.ofFn (fun i : Fin 28 => data.data.getD (4 + i.val) 0) := by
    apply List.ext_getElem
    · simp [Ir.padded]; omega
    · intro i h₁ h₂
      simp only [Ir.padded, Array.toList_ofFn, List.getElem_ofFn]
      by_cases low : i < 4
      · rw [List.getElem_append_left (by simp; omega)]
        simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
          List.getElem_take, List.drop_zero, Array.getElem_toList, Nat.zero_add,
          Array.getD_eq_getD_getElem?]
        rw [Array.getElem?_eq_getElem (by simp only [ByteArray.size_data] at *; omega)]
        rfl
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_ofFn, Nat.zero_add]
        congr 1
        simp; omega
  have four : (data.extract 0 4).data.toList.length = 4 := by simp; omega
  have head := Bytes.toNat_lt (data.extract 0 4).data.toList
  have rest := Bytes.toNat_lt (List.ofFn (fun i : Fin 28 => data.data.getD (4 + i.val) 0))
  rw [four] at head
  rw [List.length_ofFn] at rest
  rw [U256.ofBytes_eq, U256.ofBytes_eq, whole, Bytes.toNat_append, List.length_ofFn]
  apply BitVec.eq_of_toNat_eq
  generalize Bytes.toNat (data.extract 0 4).data.toList = A at head ⊢
  generalize Bytes.toNat (List.ofFn fun i : Fin 28 => data.data.getD (4 + i.val) 0) = R
    at rest ⊢
  have p28 : (256 : Nat) ^ 28 = 2 ^ 224 := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  have p4 : (256 : Nat) ^ 4 = 2 ^ 32 := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  rw [p28] at rest ⊢
  rw [p4] at head
  have big : A * 2 ^ 224 + R < 2 ^ 256 := by
    have : (A + 1) * 2 ^ 224 ≤ 2 ^ 32 * 2 ^ 224 := Nat.mul_le_mul_right _ head
    rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul] at this
    omega
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt big, Nat.mod_eq_of_lt (Nat.lt_trans head (by decide : 2 ^ 32 < 2 ^ 256))]
  rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt rest, Nat.add_zero]

theorem selected_eval (c : Ir.Context) (ρ : Ir.Vars) (long : 4 ≤ c.calldata.size) :
    (Ir.Expr.bin .shr (.lit (BitVec.ofNat 256 0xe0))
      (.input .calldata (.lit (BitVec.ofNat 256 0)))).eval c ρ =
        U256.ofBytes (c.calldata.extract 0 4) := by
  have inside : ¬ (BitVec.ofNat 256 0).toNat ≥ c.calldata.size := by
    simp only [BitVec.toNat_ofNat]; omega
  simp only [Ir.Expr.eval, Ir.Input.eval, Ir.Op2.eval, inside, ↓reduceIte]
  rw [show (BitVec.ofNat 256 0).toNat = 0 from rfl,
    show (BitVec.ofNat 256 0xe0).toNat = 224 from rfl]
  exact selected_bytes _ long

end Omegyu
