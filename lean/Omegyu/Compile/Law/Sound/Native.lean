import Omegyu.Compile.Law.Sound.Represents

/-!
# Native calls in the compiler theorem

The implementation belongs to the chain. A registered address has no
bytecode, even after a balance credit. If the source read uses the same
native operation, the interaction premise follows for every input,
including failures. The function's cryptographic behavior is a premise.

With passing controls, reversing input in the checked adapter broke
`checked_native`. Dropping the input or returned bytes and accepting a
failure each broke `native_machineCall`. Inventing one failure byte broke
`Sim.Inspects.native`.
-/

namespace Omegyu.Compile

open Evm (Native Message Block Transaction)

theorem checked_native (f : Option Nat → List UInt8 → Option (List UInt8))
    (budget : Option Nat) (input out : List UInt8) :
    Native.inspect (Native.checked f) input budget = (true, out) ↔
      f budget input = some out ∧ out.length < 2 ^ 64 := by
  cases h : f budget input with
  | none => simp [Native.checked, Native.inspect, h]
  | some bs =>
    by_cases small : bs.length < 2 ^ 64
    · simp [Native.checked, Native.inspect, h, small]
      rintro rfl
      exact small
    · simp [Native.checked, Native.inspect, h, small]
      rintro rfl
      omega

/-- Add the chain's code-free native addresses to any account relation. -/
def Sim.Models.withNatives {owner : Address} (R : Sim.Models owner) (tx : Transaction) :
    Sim.Models owner where
  rel o w := R.rel o w ∧ ∀ a, tx.precompiles a ≠ none → (w.account a).code.size = 0
  balance o w h := R.balance o w h.1
  credit o w a amount ne h := by
    refine ⟨R.credit o w a amount ne h.1, ?_⟩
    intro b native
    rw [Evm.World.credit, Evm.World.account_insert]
    split
    · next same => subst b; exact h.2 a native
    · exact h.2 b native

/-- The canonical child semantics of a native read. The input is passed
without an ABI selector. Neither branch can change the caller's world. -/
theorem native_machineCall (gas : CallGas) (block : Block) (msg : Message) (a : Address)
    (m : Ir.Machine) (input : List UInt8) {run : Native}
    (registered : msg.tx.precompiles a = some run) (empty : m.codeSize a = 0)
    (depth : Nat := 0) (below : depth < Evm.callDepth := by decide) :
    Emit.machineCall block msg depth ⟨.static, gas⟩ a 0 ⟨input.toArray⟩ m =
      match run gas.budget input with
      | some out => .returned ⟨out.val.toArray⟩ m
      | none => .reverted .empty := by
  have shallow := Nat.not_le.mpr below
  unfold Ir.Machine.codeSize at empty
  simp only [Emit.machineCall, shallow, Emit.calleeMessage, executable_empty empty, ↓reduceIte,
    Message.noCode, Option.bind, registered, List.toList_toArray]
  cases run gas.budget input <;> rfl

theorem Sim.Inspects.native {gas : CallGas} {ctx : Context} {st : State} {block : Block} {msg : Message}
    {a : Address} {run : Native} {W : State → Ir.Machine → Prop}
    (input : List UInt8) (registered : msg.tx.precompiles a = some run)
    (empty : ∀ m, W st m → m.codeSize a = 0)
    (agrees : ctx.oracle.staticCall ⟨ctx.toEnv, gas⟩ a input st = Native.inspect run input gas.budget)
    (depth : Nat := 0) (below : depth < Evm.callDepth := by decide) :
    Sim.Inspects W ctx (machineChildren block msg depth).call a input st gas := by
  unfold Sim.Inspects
  rw [agrees]
  constructor
  · unfold Native.inspect
    split
    · next bytes _ => exact bytes.property
    · exact Nat.two_pow_pos 64
  intro m world
  simp only [machineChildren, native_machineCall gas block msg a m input registered (empty m world) depth below]
  unfold Native.inspect
  cases run gas.budget input
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, world⟩

end Omegyu.Compile
