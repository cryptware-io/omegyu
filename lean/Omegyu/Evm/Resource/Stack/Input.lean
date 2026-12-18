import Omegyu.Evm.Resource.Stack.Value

/-! # Explicit restrictions on words read from calldata -/

namespace Omegyu.Evm.Gas.Stack

def load (data : ByteArray) (i : U256) : U256 :=
  if i.toNat ≥ data.size then 0 else U256.ofBytes (ByteArray.slicePadded data i.toNat 32)

/-- Byte offset from the start of calldata, including the selector.
At the end of calldata the word has the EVM's right zero padding. -/
structure Window where
  offset : U256
  lo : U256
  hi : U256
  ordered : lo ≤ hi := by decide
  deriving Repr, DecidableEq

def Window.Accepts (w : Window) (data : ByteArray) : Prop :=
  w.lo ≤ load data w.offset ∧ load data w.offset ≤ w.hi

def Window.value (w : Window) : Value := .interval w.lo.toNat w.hi.toNat

structure Input where
  /-- A successful analysis with this flag also covers static messages. -/
  allowStatic : Bool := false
  size : Value := .any
  first : Value := .any
  bounds : List Window := []
  deriving Repr, Inhabited

structure Input.Holds (input : Input) (msg : Message) : Prop where
  writable : input.allowStatic = false → msg.static = false
  size : ∀ n, input.size.Holds n (BitVec.ofNat 256 msg.data.size)
  first : ∀ n, input.first.Holds n (load msg.data 0)
  bounds : ∀ w ∈ input.bounds, w.Accepts msg.data

def Input.read (input : Input) : Value → Value
  | .const 0 => input.first
  | .const i => match input.bounds.find? (·.offset == i) with
    | some w => w.value
    | none => .any
  | _ => .any

theorem Input.Holds.read {input : Input} {msg : Message} (h : input.Holds msg)
    {n : Nat} {v : Value} {i : U256} (hv : v.Holds n i) :
    (input.read v).Holds n (load msg.data i) := by
  unfold Input.read
  split
  · change i = 0 at hv
    rw [hv]
    exact h.first _
  · rename_i off _
    change i = off at hv
    subst off
    split
    · rename_i w hit
      have bound := h.bounds w (List.mem_of_find?_eq_some hit)
      have same : w.offset = i := by simpa using List.find?_some hit
      rw [← same]
      exact Value.inside (BitVec.le_def.mp bound.1) (BitVec.le_def.mp bound.2)
    · exact Value.unknown ..
  · exact Value.unknown ..

end Omegyu.Evm.Gas.Stack
