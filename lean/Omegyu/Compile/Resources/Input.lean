import Omegyu.Compile.Resources
import Omegyu.Compile.Emit.Law.Memory
import Omegyu.Compile.Law.Lower.Bytes

/-! # The calldata facts shared by the bytecode and allocation analyses -/

namespace Omegyu.Resources.Route

open Evm.Gas

def input : Route → Stack.Input
  | .receive => { size := .const 0 }
  | .short empty => { allowStatic := true, size := .range (if empty then 0 else 1) 3 }
  | .unknown installed =>
    { allowStatic := true, size := .range 4 (2^256 - 1), first := .excluding 224 installed }
  | .method sig =>
    { allowStatic := sig.view, size := .range 4 (2^256 - 1), first := .header (selector sig.name sig.params) }
  | .within r w =>
    let parent := r.input
    { parent with bounds := w :: parent.bounds }

theorem holds_for {r : Route} {msg : Evm.Message} {allowStatic : Bool}
    (write : allowStatic = false → msg.static = false)
    (selected : r.Selects msg.data) : ({ r.input with allowStatic } : Stack.Input).Holds msg := by
  induction r with
  | receive =>
    refine ⟨write, fun _ => ?_, fun _ => Stack.Value.unknown .., by simp [input]⟩
    change msg.data.size = 0 at selected
    rw [selected]
    rfl
  | short empty =>
    refine ⟨write, fun _ => ?_, fun _ => Stack.Value.unknown .., by simp [input]⟩
    change msg.data.size < 4 ∧ (msg.data.size = 0 → empty) at selected
    simp only [input, Stack.Value.Holds, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (show msg.data.size < 2^256 by omega)]
    split
    · omega
    · have ne : msg.data.size ≠ 0 := fun e => (by assumption : ¬empty = true) (selected.2 e)
      omega
  | unknown installed =>
    obtain ⟨length, missing⟩ := selected
    refine ⟨write, fun _ => ⟨length, Nat.le_sub_one_of_lt (BitVec.ofNat 256 msg.data.size).isLt⟩,
      fun _ => ?_, by simp [input]⟩
    have long : 4 ≤ msg.data.size := Nat.le_trans length (Nat.mod_le _ _)
    change Stack.load msg.data 0 >>> 224 ∉ installed
    simpa only [Stack.load, show (0 : U256).toNat = 0 by rfl, show ¬0 ≥ msg.data.size by omega,
      ↓reduceIte, Evm.slicePadded_eq_padded, selected_bytes _ long] using missing
  | method sig =>
    obtain ⟨length, bytes⟩ := selected
    refine ⟨write, fun _ => ⟨length, Nat.le_sub_one_of_lt (BitVec.ofNat 256 msg.data.size).isLt⟩,
      fun _ => ?_, by simp [input]⟩
    have long : 4 ≤ msg.data.size := Nat.le_trans length (Nat.mod_le _ _)
    change Stack.load msg.data 0 >>> 224 = _
    simp only [Stack.load, show (0 : U256).toNat = 0 by rfl, show ¬0 ≥ msg.data.size by omega,
      ↓reduceIte, Evm.slicePadded_eq_padded, selected_bytes _ long, bytes]
  | within r w ih =>
    have base := ih selected.1
    refine ⟨write, base.size, base.first, ?_⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact selected.2
    · exact base.bounds q rest

theorem input_holds {r : Route} {msg : Evm.Message} (write : msg.static = false)
    (selected : r.Selects msg.data) : r.input.Holds msg :=
  holds_for (allowStatic := r.input.allowStatic) (fun _ => write) selected

end Omegyu.Resources.Route
