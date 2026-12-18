import Omegyu.Compile.Emit.Law.Callee
import Omegyu.Compile.Emit.Law.Bytes
import Omegyu.Compile.Law.Lower.Spec

/-!
# A source state on the machine

`Represents`: a source state is represented in the machine's world when a
machine of intermediate code represents it (`Sim.World`) and describes the
world (`Emit.Mirrors`).  `Fits`: the block and the message carry the facts
of the source's context.

From both, a call starts in intermediate code as lowering and emission
assume (`entry_assumes`, `entry_start`): the context reads the block and the
message (`irContext`), the machine has empty memory, nothing returned and
the heap where the emitted code's starts (`entryMachine`).

The oracle describes the requests reached in the source. The EVM
caller supplies the machine's side of the agreement.
-/

namespace Omegyu.Compile

open Omegyu.Evm (Block Message)

/-- The block and the message of a call carry the facts of the source's
context. -/
structure Fits (ctx : Context) (block : Block) (msg : Message) : Prop where
  self : msg.self = ctx.self
  caller : msg.caller = ctx.caller
  origin : msg.origin = ctx.origin
  value : msg.value = ctx.callvalue
  sameBlock : block = ctx.toBlock
  sameTx : msg.tx = ctx.tx

/-- A source state in the machine's world, for the contract at `self`: a
machine of intermediate code represents the state and describes the world.
Its storage at the slots of the layout's places, its ether, nonce, events and
the ether of every other account are the world's. -/
def Represents (C : Contract) (used : Slot.Footprint) {owner : Address}
    (R : Sim.Models owner) (st : State) (w : Evm.World) : Prop :=
  ∃ m : Ir.Machine, Sim.World C.layout used R st m ∧ Emit.Mirrors owner m w

/-- Both kinds of child execution from a top-level message. -/
noncomputable def machineChildren (block : Block) (msg : Message) (depth : Nat := 0) : Ir.Children :=
  ⟨Emit.machineCall block msg depth, Emit.machineCreate block msg depth⟩

/-- The context of intermediate code for a call: the block's and the
message's facts, where the code ends and the child frames' replies. -/
def irContext (block : Block) (msg : Message) (codeEnd : Nat)
    (children : Ir.Children) : Ir.Context :=
  { address := msg.self, caller := msg.caller, origin := msg.origin, tx := msg.tx
    callvalue := msg.value
    calldata := msg.data, code := msg.code, codeEnd, block, toChildren := children }

/-- A machine at the start of a call: empty memory, nothing returned and
the heap at `heap`. -/
def entryMachine (m : Ir.Machine) (heap : Nat) : Ir.Machine :=
  { m with memory := fun _ => 0, heap, returned := .empty }

theorem executable_empty {w : Evm.World} {a : Address} (empty : (w.account a).code.size = 0) :
    (w.executable a).size = 0 := by
  simp only [Evm.World.executable, Evm.delegationTarget, empty, show (0 : Nat) ≠ 23 by decide,
    false_and, ↓reduceIte]

theorem empty_machineCall (block : Block) (msg : Message) (depth : Nat := 0) :
    Sim.EmptyReply msg.tx (Emit.machineCall block msg depth) := by
  intro kind a v input m empty ordinary
  by_cases shallow : Evm.callDepth ≤ depth
  · right; simp [Emit.machineCall, shallow]
  left
  simp only [Ir.Machine.codeSize] at empty
  simp only [Emit.machineCall, Emit.calleeMessage, shallow, executable_empty empty, Message.noCode,
    Option.bind, ordinary, ↓reduceIte]

/-- A source state that some machine represents is represented by that
machine at the start of a call. -/
theorem entry_world {l : Layout} {used : Slot.Footprint} {st : State} {m : Ir.Machine}
    {owner : Address} {R : Sim.Models owner} (w : Sim.World l used R st m) (heap : Nat) :
    Sim.World l used R st (entryMachine m heap) :=
  { kept := w.kept, canonical := w.canonical, balance := w.balance, others := w.others
    logs := w.logs, nonce := w.nonce }

/-- How a call starts, as emitted code assumes. -/
theorem entry_start {cert : Emit.Check.Certificate} {codeEnd : Nat} {block : Block}
    {msg : Message} {world : Evm.World} {m : Ir.Machine} (children : Ir.Children)
    (mir : Emit.Mirrors msg.self m world) :
    Emit.Start cert codeEnd block msg world (irContext block msg (codeEnd + cert.runtimeSize) children)
      (entryMachine m cert.heapBase) :=
  { address := rfl, caller := rfl, origin := rfl, callvalue := rfl, calldata := rfl, code := rfl
    codeEnd := rfl, sameBlock := rfl, sameTx := rfl, cells := rfl
    memory := rfl, heap := rfl, returned := rfl
    mirrors := Emit.Check.Mirrors.remachine (m := m) mir rfl rfl rfl rfl rfl }

/-- How a call starts, as lowering assumes. -/
theorem entry_assumes {C : Contract} {used : Slot.Footprint} {scratch : Nat}
    {ctx : Context} {st : State} {block : Block} {msg : Message} {m : Ir.Machine} {codeEnd : Nat}
    {children : Ir.Children} {heap : Nat} (separates : Hash.Separates keccakWords used C.layout)
    (facts : Fits ctx block msg) {R : Sim.Models ctx.self}
    (empty : Sim.EmptyReply msg.tx children.call)
    (state : Sim.World C.layout used R st m) (above : scratch ≤ heap) (bounded : heap < 2 ^ 64) :
    Sim.Assumes C used scratch ctx R (irContext block msg codeEnd children) st
      (entryMachine m heap) :=
  { separates
    facts :=
      { address := facts.self, caller := facts.caller, origin := facts.origin
        callvalue := facts.value, sameBlock := facts.sameBlock, sameTx := facts.sameTx }
    unguarded := rfl
    empty := facts.sameTx ▸ empty
    world := entry_world state heap
    heap := above
    bounded }

end Omegyu.Compile
