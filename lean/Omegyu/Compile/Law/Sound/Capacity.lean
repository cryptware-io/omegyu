import Omegyu.Compile.Law.Sound.Emitted
import Omegyu.Compile.Law.Sound.Lowered
import Omegyu.Compile.Law.Sound.Represents

/-!
# Capacity checks reached by this invocation

The diagnostic comes from executing the original lowered program. Its
entry heap is the one chosen by the checked emitter for this code. The
machine starts in the supplied world with this message and its child
calls. Neither the revert payload nor a request from an unrelated run
can establish that a particular check was reached.

The IR optimizer preserves the diagnostic. The EVM reports just its ABI
encoding, so the evidence lives in the proof and costs no extra opcode.

Eight unchanged controls passed. The following mutations failed.

| Change | Proof rejecting it |
|---|---|
| Report a normal revert, zero the allocation size, or always fail | `allocate_does` |
| Drop the offset from a failed encoding check | `advance_does` |
| Record zero for a known oversized buffer | `needsSpace_sat` |
| Record zero for a full zero-width array | `snoc_sat` |
| Fail every zero-byte request | `overruns_exceeds` |
| Check for panic 0x11 at the capacity terminal | `walk_limit` |
| Replay from heap zero or use unrelated empty bytes | `reached` |
| Remove the inequality or the link to the invocation | `Ended.revert`, `Ended.of_fits` |
| Drop rollback from the capacity case | `Ended.revert` |
-/

namespace Omegyu.Compile

variable {backend : Target}

open Omegyu.Evm (Block Message)

/-- The unoptimized program reached this request with the heap and code
size of the given compilation. The inequality is a separate obligation. -/
def Reached (backend : Target) (C : Contract) (source : LowerM Ir.Code) (share : Bool)
    (runtimeSize : Nat) (bytes : ByteArray) (block : Block) (msg : Message) (world : Evm.World)
    (d : Ir.Demand) (depth : Nat := 0) : Prop :=
  ∃ raw g emitted cert m,
    source.run { slots := slots C } = .ok (raw, g) ∧
    Emit.emittedChecked (optimised backend share raw) g.scratch runtimeSize = .ok (emitted, cert) ∧
    assembled emitted backend = .ok bytes ∧ Emit.Mirrors msg.self m world ∧
    raw.run (irContext block msg (bytes.size + cert.runtimeSize) (machineChildren block msg depth))
      {} (entryMachine m cert.heapBase) = .limited d

/-- A request reached in the executable prefix of this installed image. -/
def CallLimit (C : Contract) (out : Compiled backend) (block : Block) (msg : Message)
    (world : Evm.World) (d : Ir.Demand) : Prop :=
  ∃ share, compile C share backend = .ok out ∧
    ∃ depth, Reached backend C (runtime C) share 0 out.runtime block msg world d depth

/-- A request reached in the constructor linked to this exact runtime.
The code size seen by the constructor includes the runtime suffix. -/
def DeployLimit (C : Contract) (out : Compiled backend) (block : Block) (msg : Message)
    (world : Evm.World) (d : Ir.Demand) : Prop :=
  ∃ share ctor, link C out.runtime share backend = .ok out ∧ out.creation = ctor ++ out.runtime ∧
    Reached backend C (creation C out.runtime.size) share out.runtime.size ctor block msg world d

/-- Replay the same failed request before optimization, including when
procedure sharing changes the stack and the emitter's memory requirements. -/
theorem reached {depth : Nat} {C : Contract} {source : LowerM Ir.Code} {share : Bool} {runtimeSize : Nat}
    {bytes : ByteArray} {block : Block} {msg : Message} {world : Evm.World}
    {program : Ir.Code} {scratch : Nat} {emitted : Array Evm.Instr}
    {cert : Emit.Check.Certificate} {m : Ir.Machine}
    (low : lowered (slots C) source share backend = .ok (program, scratch))
    (emit : Emit.emittedChecked program scratch runtimeSize = .ok (emitted, cert))
    (asm : assembled emitted backend = .ok bytes) (mir : Emit.Mirrors msg.self m world)
    (d : Ir.Demand)
    (run : program.run
      (irContext block msg (bytes.size + cert.runtimeSize) (machineChildren block msg depth))
      {} (entryMachine m cert.heapBase) = .limited d) :
    Reached backend C source share runtimeSize bytes block msg world d depth := by
  obtain ⟨raw, g, built, rfl, rfl⟩ := lowered_inv low
  refine ⟨raw, g, emitted, cert, m, built, emit, asm, mir, ?_⟩
  rw [run_optimised backend _ _ _ _ rfl] at run
  exact run

end Omegyu.Compile
