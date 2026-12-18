import Omegyu.Evm.Resource.Stack.Flow
import Omegyu.Evm.Law.Reads

/-!
# Calldata facts surviving a copy to memory

Track one contiguous slice. The length is a lower bound on bytes actually
copied. Only a complete word inside the slice supports a refined MLOAD.
Disjoint writes preserve the slice. A new calldata copy replaces it.
-/

namespace Omegyu.Evm.Gas.Stack

private theorem padded_load (data : ByteArray) (i : U256) :
    U256.ofBytes (ByteArray.slicePadded data i.toNat 32) = load data i := by
  unfold load
  split
  · rename_i past
    have zeros : ByteArray.slicePadded data i.toNat 32 = ByteArray.slicePadded .empty 0 32 := by
      simp only [slicePadded_data, show ByteArray.empty.size = 0 by rfl,
        show ∀ j, ¬i.toNat + j < data.size by intro; omega, Nat.not_lt_zero, ↓reduceDIte]
    rw [zeros]
    decide +kernel
  · rfl

structure Slice where
  input : Input := {}
  dst : Nat := 0
  src : Nat := 0
  count : Nat := 0
  deriving Repr, Inhabited

namespace Slice

def read (s : Slice) (i : U256) : Value :=
  let start := s.src + (i.toNat - s.dst)
  if s.dst ≤ i.toNat ∧ i.toNat + 32 ≤ s.dst + s.count ∧ start < 2^256 then
    s.input.read (.const (BitVec.ofNat 256 start))
  else .any

def Holds (s : Slice) (m : Evm.Memory) : Prop :=
  ∀ i n, (s.read i).Holds n (U256.ofBytes (m.read i.toNat 32))

theorem empty (m : Evm.Memory) : Holds {} m := by
  intro i n
  simp [read]
  exact Value.unknown ..

def capture (x : State) : Slice :=
  match get x.values 0, get x.values 1 with
  | .const dst, .const src =>
    ⟨x.input, dst.toNat, src.toNat, (get x.values 2).lower⟩
  | _, _ => {}

open Prague (word)

/-- The concrete effect of a successful instruction, including the
observation made by a read before any memory expansion. -/
inductive Mode where
  | unchanged | forget | copy | load

def mode : Op → Mode
  | .calldatacopy => .copy
  | .mload => .load
  | .keccak256 | .log _ | .codecopy | .extcodecopy | .returndatacopy
  | .mcopy | .mstore | .mstore8 | .call | .callcode | .delegatecall | .staticcall => .forget
  | _ => .unchanged

def EffectOf (f : Frame) (mem : Evm.Memory) (xs : List U256) : Mode → Prop
  | .unchanged => mem = f.memory
  | .forget => True
  | .copy =>
    let r := Evm.Memory.range (word f.stack 0) (word f.stack 2)
    mem = f.memory.write r.1 (ByteArray.slicePadded f.msg.data (word f.stack 1).toNat r.2)
  | .load =>
    let i := (word f.stack 0).toNat
    mem = f.memory.touch i 32 ∧ word xs 0 = U256.ofBytes (f.memory.read i 32)

variable {s : Slice} {f t : Frame} {x y : State} {image : Image}

theorem copied (h : Stack.Holds image x f)
    (eq : EffectOf f t.memory t.stack .copy) : (capture x).Holds t.memory := by
  unfold capture
  split
  · rename_i dst src d e
    have dstEq := h.stack.words 0
    have srcEq := h.stack.words 1
    rw [d] at dstEq
    rw [e] at srcEq
    change word f.stack 0 = dst at dstEq
    change word f.stack 1 = src at srcEq
    have low := (h.stack.words 2).lower
    intro i n
    dsimp only [read]
    split
    · rename_i room
      have nz : word f.stack 2 ≠ 0 := by
        intro zero
        rw [zero] at low
        simp at low
        omega
      simp only [EffectOf, Evm.Memory.range, dstEq, srcEq, nz, ↓reduceIte] at eq
      rw [eq, Evm.Memory.read_copy _ _ room.1 (by omega)]
      have same := h.args.read (n := n) (v := .const (BitVec.ofNat 256
        (src.toNat + (i.toNat - dst.toNat)))) (i := BitVec.ofNat 256
        (src.toNat + (i.toNat - dst.toNat))) rfl
      rw [← padded_load, BitVec.toNat_ofNat, Nat.mod_eq_of_lt room.2.2] at same
      exact same
    · exact Value.unknown ..
  · exact empty _

def refine (s : Slice) (x y : State) : State :=
  match get x.values 0 with
  | .const i => { y with values := y.values.set 0 (s.read i) }
  | _ => y

theorem loaded (valid : s.Holds f.memory) (h : Stack.Holds image x f)
    (ok : Stack.Holds image y t) (eq : EffectOf f t.memory t.stack .load) :
    Stack.Holds image (s.refine x y) t ∧ s.Holds t.memory := by
  constructor
  · unfold refine
    split
    · rename_i i key
      have ix := h.stack.words 0
      rw [key] at ix
      change word f.stack 0 = i at ix
      have read := eq.2
      rw [ix] at read
      have same := valid i t.returndata.size
      rw [← read] at same
      have rel := ok.stack.set 0 same
      have noop : t.stack.set 0 (word t.stack 0) = t.stack := by
        cases t.stack <;> rfl
      rw [noop] at rel
      exact { ok with stack := rel }
    · exact ok
  · intro i n
    rw [eq.1, Evm.Memory.read_touch]
    exact valid i n

end Slice

end Omegyu.Evm.Gas.Stack
