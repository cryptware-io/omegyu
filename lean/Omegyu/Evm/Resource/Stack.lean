import Omegyu.Evm.Resource.Stack.Analysis
import Omegyu.Evm.Resource.Output
import Omegyu.Evm.Law.Assemble

/-!
# Analysing executable prefixes

The same proof covers any appended data, including all possible constructor
results. Execution may not enter that data. Calls interpreted by the machine
obey the memory bound automatically, including exceptional children.
-/

namespace Omegyu.Evm

theorem Boundary.append {code data : ByteArray} {p : Nat}
    (atOp : Boundary code Op.decode p) (inside : p ≤ code.size) :
    Boundary (code ++ data) Op.decode p := by
  induction atOp with
  | start => exact .start
  | @next n _ lt ih =>
    have same := Op.decode_append (b := data) inside
    rw [← same]
    exact .next (ih (Nat.le_of_lt lt)) (by rw [ByteArray.size_append]; omega)

namespace Gas.Stack

theorem enter {code data : ByteArray} {msg : Message} {input : Input}
    (b : Block) (world : World) (loaded : msg.code = code ++ data)
    (args : input.Holds msg) :
    Holds (image code) { input } (Frame.enter b msg world) := by
  rw [image_eq]
  refine ⟨⟨?_, ?_⟩, args, rfl, .nil, Nat.le_refl 0⟩
  · intro pc within
    change Op.decode msg.code pc = Op.decode code pc
    rw [loaded]
    exact Op.decode_append within
  · intro pc marked
    obtain ⟨atOp, lt, eq⟩ := (jumpdests_iff code pc).mp marked
    change (jumpdests msg.code).getD pc false = true
    rw [loaded, jumpdests_iff]
    refine ⟨atOp.append (Nat.le_of_lt lt), by rw [ByteArray.size_append]; omega, ?_⟩
    exact (Op.decode_append (by rw [eq]; exact lt)).trans eq

def Replies.ofBound {oracle : Oracle} {limit : Nat → Nat}
    (external : Fork.ReplyBound oracle limit) : Replies oracle where
  bound _ _ k := ⟨k, max (32 * Memory.capacity k) (limit k)⟩
  sound _ _ _ le settled := by
    refine ⟨Nat.le_trans (Nat.sub_le ..) le, ?_⟩
    generalize Gas.enter _ _ _ _ _ _ _ = entry at settled
    cases settled with
    | refused | collision => exact Nat.zero_le _
    | completed paid => exact Fork.child_output external paid le

def Replies.interpreted : Replies (simulate .prague) :=
  ofBound (Fork.simulate_bound fun _ => 0)

end Gas.Stack

end Omegyu.Evm
