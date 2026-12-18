import Omegyu.Evm.Gas.Instruction
import Omegyu.Evm.Gas.Authorization

/-!
# Decoded transaction inputs and Prague intrinsic charges

An envelope describes the transaction before fork-specific admission.
The reference price counts bytes and keys independently of the fold.
Adding one gas to the executable price broke `pragueIntrinsic_eq`.
-/

namespace Omegyu.Evm.Gas

abbrev AccessList := List (Address × List U256)

structure Envelope where
  sender : Address
  to : Option Address
  gas : Nat
  data : ByteArray := .empty
  value : U256 := 0
  access : AccessList := []
  tx : Transaction := {}
  authorizations : List (Option Authorization) := []

namespace Envelope

/-- EIP-7623 charges at least ten gas per calldata token after refunds.
The execution budget is still calculated from the intrinsic cost. -/
def calldataFloor (t : Envelope) : Nat :=
  let zeros := t.data.data.toList.count 0
  21000 + 10 * (zeros + 4 * (t.data.size - zeros))

def bytePrice (b : UInt8) : Nat := if b = 0 then 4 else 16

def accessPrice (xs : AccessList) : Nat :=
  (xs.map fun pair => 2400 + 1900 * pair.2.length).sum

def pragueIntrinsic (t : Envelope) : Nat :=
  let creation := if t.to.isNone then 32000 + 2 * words t.data.size else 0
  21000 + (t.data.data.toList.map bytePrice).sum + accessPrice t.access + creation +
    25000 * t.authorizations.length

theorem data_cost (xs : List UInt8) :
    (xs.map bytePrice).sum + 12 * xs.count 0 = 16 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases zero : x = 0 <;>
      simp [bytePrice, zero] <;> omega

theorem access_cost (xs : AccessList) :
    accessPrice xs = 2400 * xs.length + 1900 * (xs.map (fun pair => pair.2.length)).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [accessPrice] at *; omega

end Envelope
end Omegyu.Evm.Gas

namespace Omegyu.Evm.Prague

open Gas

def intrinsic (t : Envelope) : Nat :=
  let zeros := t.data.data.toList.count 0
  let bytes := 4 * zeros + 16 * (t.data.size - zeros)
  let keys := (t.access.flatMap Prod.snd).length
  let base := match t.to with
    | some _ => 21000
    | none => 53000 + 2 * ((t.data.size + 31) / 32)
  base + bytes + 2400 * t.access.length + 1900 * keys + 25000 * t.authorizations.length

theorem intrinsic_eq (t : Envelope) : t.pragueIntrinsic = intrinsic t := by
  have price := Envelope.data_cost t.data.data.toList
  have zeros := List.count_le_length (a := (0 : UInt8)) (l := t.data.data.toList)
  simp only [Array.length_toList, ByteArray.size_data] at price zeros
  unfold Envelope.pragueIntrinsic intrinsic
  rw [Envelope.access_cost, List.length_flatMap]
  cases t.to <;> simp [words] at price zeros ⊢ <;> omega

/-- Count zero bytes once. The direct list sum uses one interpreter
frame per byte of calldata, including the whole init code on creation. -/
@[csimp] theorem pragueIntrinsic_eq : @Envelope.pragueIntrinsic = @intrinsic :=
  funext intrinsic_eq

end Omegyu.Evm.Prague
