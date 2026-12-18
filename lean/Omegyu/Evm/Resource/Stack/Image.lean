import Omegyu.Data.LittleEndian
import Omegyu.Evm.Law.Bounds.Memory
import Omegyu.Logic.Bytes

/-!
# Instruction lookup for resource proofs

The kernel reduces arithmetic on natural numbers directly. Index the code
and its jump destinations with shifts so repeated lookups don't reduce the
list behind a byte array. `image_eq` proves that both lookups agree with
the machine at every offset, including positions beyond the end of code.

Reading the opcode as data or multiplying by 255 broke `decode_eq`.
Stepping one byte per instruction or marking the next position broke
`labels_step`.
-/

namespace Omegyu.Evm.Gas.Stack

structure Image where
  size : Nat
  read : Nat → Op
  marked : Nat → Bool

namespace Image

open LittleEndian

private theorem byte_code (code : ByteArray) (i : Nat) :
    byte (pack code.data.toList) i = (if h : i < code.size then code[i] else 0).toNat := by
  rw [byte_pack, Array.getElem?_toList, getElem?_def]
  split <;> split <;> first | rfl | contradiction

/-- Index the first byte at the low end. PUSH operands still read in big-endian order. -/
private def decode (data pc : Nat) : Op :=
  Op.ofByte (byte data pc) fun n =>
    BitVec.ofNat 256 ((List.range n).foldl (fun a j => a * 256 + byte data (pc + 1 + j)) 0)

private theorem decode_eq (code : ByteArray) :
    decode (pack code.data.toList) = Op.decode code := by
  funext pc
  unfold decode Op.decode
  rw [byte_code]
  congr 1
  funext n
  simp only [U256.ofBytes_eq, slicePadded_data, List.range_eq_range',
    Bytes.toNat, List.foldl_map, byte_code]

private def labels (read : Nat → Op) (size : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, pc =>
    if pc < size then
      let op := read pc
      let rest := labels read size n (pc + op.size)
      if op == .jumpdest then rest ||| (1 <<< pc) else rest
    else 0

private theorem labels_step {read : Nat → Op} {size pc : Nat} (n i : Nat) (lt : pc < size) :
    (labels read size (n + 1) pc).testBit i = true ↔
      (i = pc ∧ read pc = .jumpdest) ∨
        (labels read size n (pc + (read pc).size)).testBit i = true := by
  have bit : ((1 : Nat) <<< pc).testBit i = true ↔ i = pc := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [eq_comm]
  simp only [labels, lt, ↓reduceIte]
  by_cases h : read pc = .jumpdest
  · simp only [h, beq_self_eq_true, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, bit, and_true]
    exact or_comm
  · simp [h]

private theorem labels_sound {code : ByteArray} {pc i : Nat} (n : Nat)
    (boundary : Boundary code Op.decode pc)
    (hit : (labels (Op.decode code) code.size n pc).testBit i = true) :
    Boundary code Op.decode i ∧ i < code.size ∧ Op.decode code i = .jumpdest := by
  induction n generalizing pc with
  | zero => simp [labels] at hit
  | succ n ih =>
    by_cases lt : pc < code.size
    · rcases (labels_step n i lt).mp hit with ⟨rfl, eq⟩ | next
      · exact ⟨boundary, lt, eq⟩
      · exact ih (.next boundary lt) next
    · simp [labels, lt] at hit

/-- Every instruction boundary starts a suffix of the scan. One step
consumes at least one byte, so the scan has enough steps left. -/
private theorem suffix {code : ByteArray} {pc : Nat} (boundary : Boundary code Op.decode pc) :
    ∃ n, code.size ≤ pc + n ∧ ∀ i, (labels (Op.decode code) code.size n pc).testBit i = true →
      (labels (Op.decode code) code.size code.size 0).testBit i = true := by
  induction boundary with
  | start => exact ⟨code.size, by omega, fun _ h => h⟩
  | @next pc _ lt ih =>
    obtain ⟨_ | n, enough, keep⟩ := ih
    · omega
    have := Op.size_pos (Op.decode code pc)
    exact ⟨n, by omega, fun i hit => keep i ((labels_step n i lt).mpr (.inr hit))⟩

private theorem labels_eq (code : ByteArray) (i : Nat) :
    (labels (Op.decode code) code.size code.size 0).testBit i = (jumpdests code).getD i false := by
  apply Bool.eq_iff_iff.mpr
  rw [jumpdests_iff]
  refine ⟨labels_sound _ .start, ?_⟩
  rintro ⟨boundary, lt, eq⟩
  obtain ⟨_ | n, enough, keep⟩ := suffix boundary
  · omega
  exact keep i ((labels_step n i lt).mpr (.inl ⟨rfl, eq⟩))

end Image

def image (code : ByteArray) : Image :=
  let read := Image.decode (LittleEndian.pack code.data.toList)
  let mask := Image.labels read code.size code.size 0
  ⟨code.size, read, fun i => mask.testBit i⟩

private def direct (code : ByteArray) : Image :=
  let targets := jumpdests code
  ⟨code.size, Op.decode code, fun i => targets.getD i false⟩

/-- Compiled checks use the machine's byte arrays directly. -/
@[csimp] theorem image_eq : image = direct := by
  funext code
  unfold image direct
  rw [Image.decode_eq]
  exact congrArg (Image.mk code.size (Op.decode code)) (funext (Image.labels_eq code))

end Omegyu.Evm.Gas.Stack
