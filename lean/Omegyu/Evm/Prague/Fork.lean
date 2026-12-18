import Omegyu.Evm.Fork.Spec
import Omegyu.Evm.Prague.Semantics.Law

/-!
# The Prague revision

The reference byte tables and dynamic price specification are
independent of the operand-indexed tariffs used for execution.
-/

namespace Omegyu.Evm

open Gas

namespace Prague

def instructions : InstructionSpec where
  format f := expected (byte f)
  semantics := Semantics.instruction
  height := height
  memory f := (peakBytes f + 31) / 32
  debit := debit
  minimum _ _ f := if classOf f = 0x55 then 2301 else 0
  action := request
  accounts _ j f a := a ∈ j.accounts ∨ touched (classOf f) (word f.stack) = some a ∨
    delegated (classOf f) (word f.stack) f.world = some a
  slots _ j f a k := (a, k) ∈ j.slots ∨ key (classOf f) f.msg.self (word f.stack) = some (a, k)
  refund w j f := j.refund + refund (classOf f) (word f.stack) w j f

abbrev version : Hardfork where
  instructions := instructions
  system := {
    precompiles := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
    depositPerByte := Gas.depositPerByte
    callDepth := Evm.callDepth
    deletes := fun j a => decide (a ∈ j.created) }
  transactions := {
    maxBlockGas := 2^63 - 1
    intrinsic := intrinsic
    floor := Envelope.calldataFloor
    refundQuotient := 5
    positive := by decide
    blobGas := 131072
    warmCoinbase := true }

theorem certified : Implements instructions .prague where
  decoded f := by
    obtain ⟨op, width, arity, base⟩ := decoded f
    exact Prod.ext op (Prod.ext width (Prod.ext arity base))
  semantics := Semantics.agreement
  matchesSpec q h := by
    have ok := instruction q h
    have mem := ok.memory
    have stack := ok.stack
    rw [Semantics.agreement] at mem stack
    exact ⟨ok.charge, threshold q, ok.control, ⟨ok.journal.accounts, ok.journal.slots,
      ok.journal.credit, ok.journal.created, ok.journal.deletions⟩, ok.allocation, mem, stack⟩
  progress q free := by
    have done := q.free_halts free
    rw [Semantics.agreement] at done
    exact done
  successors q h := by
    have ok := q.successors h
    rw [Semantics.agreement] at ok
    exact ok

abbrev rules : ForkRules version where
  instructions := .prague
  checked := certified
  intrinsic := Envelope.pragueIntrinsic
  intrinsic_eq := intrinsic_eq

end Prague

abbrev Fork.prague : Fork := ⟨Prague.version, Prague.rules⟩

end Omegyu.Evm
