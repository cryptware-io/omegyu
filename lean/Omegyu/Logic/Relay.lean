import Omegyu.Dsl.Creation
import Omegyu.Compile.Emit.Law.Memory
import Omegyu.Ir.Law.Memory.Bytes
import Omegyu.Logic.Wire

/-! # The fixed CREATE3 byte strings on the Lean EVM

With a passing control, changing the pushed runtime or the return
offset broke `relay_installs`. Replacing CALLDATACOPY with CODECOPY
broke `stepCopy` and replacing CREATE with CREATE2 broke both
`relay_installs` and `forwards`.
-/

namespace Omegyu.Create3

open Evm

def runtime : ByteArray := ⟨#[0x36, 0x3d, 0x3d, 0x37, 0x36, 0x3d, 0x34, 0xf0]⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem allData (data : ByteArray) : ByteArray.slicePadded data 0 data.size = data := by
  rw [slicePadded_eq_padded]
  apply ByteArray.ext
  apply Array.ext
  · simp [Ir.padded]
  intro _ _ _
  simp [Ir.padded, Array.getD_eq_getD_getElem?]

private theorem region (n : Nat) (small : n ≤ 49152) :
    Memory.range 0 (BitVec.ofNat 256 n) = (0, n) := by
  simp only [Memory.range]
  have eq : (BitVec.ofNat 256 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  split
  · rename_i zero
    rw [zero] at eq
    simp [← eq]
  · rw [eq]; rfl

def copied (b : Block) (msg : Message) (w : Evm.World) : Frame :=
  { Frame.enter b {msg with code := runtime} w with
    pc := 7
    memory := ({} : Memory).write 0 msg.data
    stack := [msg.value, 0, BitVec.ofNat 256 msg.data.size] }

private theorem stepCopy (b : Block) (msg : Message) (w : Evm.World)
    (small : msg.data.size ≤ 49152) :
  let f := { Frame.enter b {msg with code := runtime} w with
    pc := 3, stack := [0, 0, BitVec.ofNat 256 msg.data.size] }
  step f = .next { f with
      pc := 4, stack := []
      memory := ({} : Memory).write 0 msg.data } := by
    intro f
    change Frame.operate .machine f .calldatacopy = _
    have allowed : Limits.machine.allows (0, msg.data.size) = true := by
      simp [Limits.allows, Limits.machine, Memory.limit]
      omega
    simp only [Frame.operate, f, Frame.enter, Op.takes, Op.plan, operands?, List.length_cons,
      List.length_nil, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      Nat.le_refl, ↓reduceIte, region _ small, Limits.perform, List.all_cons, List.all_nil,
      allowed, Bool.true_and]
    rw [show (0 : U256).toNat = 0 from rfl, allData]
    rfl

private theorem next {b a : Frame} {n d : Nat} {w : Evm.World}
    (h : step a = .next b) : Frame.run .machine (n+1) d w a = Frame.run .machine n d w b := by
  rw [Frame.run, h]

theorem copies (b : Block) (msg : Message) (w : Evm.World) (fuel depth : Nat)
    (small : msg.data.size ≤ 49152) :
    Frame.run .machine (fuel + 7) depth w (.enter b {msg with code := runtime} w) =
      Frame.run .machine fuel depth w (copied b msg w) := by
  let f := Frame.enter b {msg with code := runtime} w
  let n := BitVec.ofNat 256 msg.data.size
  let g := {f with memory := ({} : Memory).write 0 msg.data}
  refine (next (b := {f with pc := 1, stack := [n]}) rfl).trans ?_
  refine (next (b := {f with pc := 2, stack := [0,n]}) rfl).trans ?_
  refine (next (b := {f with pc := 3, stack := [0,0,n]}) rfl).trans ?_
  refine (next (stepCopy b msg w small)).trans ?_
  refine (next (b := {g with pc := 5, stack := [n]}) rfl).trans ?_
  refine (next (b := {g with pc := 6, stack := [0,n]}) rfl).trans ?_
  exact next rfl

theorem relay_installs (b : Block) (msg : Message) (w : Evm.World) (fuel depth : Nat) :
    Frame.run .machine (fuel + 6) depth w
      (.enter b {msg with code := ⟨relay.toArray⟩} w) = ⟨.returned runtime, w⟩ := by
  let f := Frame.enter b {msg with code := ⟨relay.toArray⟩} w
  let code : U256 := 0x363d3d37363d34f0
  let g := {f with memory := ({} : Memory).write 0 code.toBytes}
  have push : Op.decode ⟨relay.toArray⟩ 0 = .push 8 0x363d3d37363d34f0 := by decide +kernel
  have start : step f = .next {f with pc := 9, stack := [code]} := by
    unfold step
    rw [show f.msg.code = ⟨relay.toArray⟩ from rfl, show f.pc = 0 from rfl, push]
    rfl
  refine (next start).trans ?_
  refine (next (b := {f with pc := 10, stack := [0,code]}) rfl).trans ?_
  refine (next (b := {g with pc := 11}) rfl).trans ?_
  have eight : Op.decode ⟨relay.toArray⟩ 11 = .push 1 8 := by decide +kernel
  have at11 : step {g with pc := 11} = .next {g with pc := 13, stack := [8]} := by
    unfold step
    simp only [show g.msg.code = ⟨relay.toArray⟩ from rfl, eight]
    rfl
  refine (next at11).trans ?_
  let last := {g with pc := 15, stack := [24,8]}
  have offset : Op.decode ⟨relay.toArray⟩ 13 = .push 1 24 := by decide +kernel
  have at13 : step {g with pc := 13, stack := [8]} = .next last := by
    unfold step
    simp only [show g.msg.code = ⟨relay.toArray⟩ from rfl, offset]
    rfl
  refine (next at13).trans ?_
  have halt : step last = .halt (.returned (g.memory.read 24 8)) := rfl
  rw [Frame.run, halt]
  have bytes : (({} : Memory).write 0 (0x363d3d37363d34f0 : U256).toBytes).read 24 8 = runtime :=
    by decide +kernel
  exact congrArg (fun x => Result.mk (.returned x) w) bytes

/-- On a non-static invocation with valid init length, the relay
executes CREATE on the entire input with the full call value. -/
theorem forwards (b : Block) (msg : Message) (w : Evm.World)
    (small : msg.data.size ≤ 49152) (mutable : msg.static = false) :
    let f := copied b msg w
    let scene := {f.toScene with memory := f.memory.touch 0 msg.data.size}
    match Effect.create f.msg scene msg.value msg.data none with
    | .invoke ctor initial resume =>
      step f = .call ⟨none, ctor, initial, fun result world =>
        let (address, done) := resume result world
        {f with toScene := done, pc := 8, stack := [address]}⟩
    | _ => False := by
  intro f scene
  have allowed : Limits.machine.allows (0, msg.data.size) = true := by
    simp [Limits.allows, Limits.machine, Memory.limit]
    omega
  have bytes : f.memory.read 0 msg.data.size = msg.data := by
    rw [Memory.read_view]
    unfold f copied
    simp only [Memory.view_write, Ir.Memory.read_write_self]
  have eq : (BitVec.ofNat 256 msg.data.size).toNat = msg.data.size :=
    Nat.mod_eq_of_lt (by omega)
  have result : step f = Frame.operate .machine f .create := rfl
  rw [result]
  simp only [Frame.operate, show f.stack = [msg.value, 0, BitVec.ofNat 256 msg.data.size] from rfl,
    Op.takes, Op.plan, operands?, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero, Nat.le_refl, ↓reduceIte, region _ small,
    Limits.perform, List.all_cons, List.all_nil, allowed, Bool.true_and, eq,
    show f.msg.static = false from mutable, Bool.false_eq_true, Nat.not_lt.mpr small, bytes]
  rfl

end Omegyu.Create3
