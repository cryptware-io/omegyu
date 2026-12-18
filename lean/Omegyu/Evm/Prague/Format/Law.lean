import Omegyu.Evm.Prague.Format
import Omegyu.Evm.Gas.Schedule.Law

/-!
# Decoding, minimum charges and the operand stack

The finite check covers 256 first bytes. The separate payload law
lifts it to arbitrary immediates, including truncated pushes.
-/

namespace Omegyu.Evm.Prague

def byte (f : Frame) : Nat :=
  (if h : f.pc < f.msg.code.size then f.msg.code[f.pc] else (0 : UInt8)).toNat

def format (op : Op) : Nat × Nat × Nat × Nat :=
  (op.opcode.toNat, op.size, op.takes, Gas.base op)

def expected (b : Nat) : Nat × Nat × Nat × Nat :=
  (canonical b, width b, (stack b).1, minimum b)

set_option maxHeartbeats 3000000 in
theorem formats : ∀ b : Fin 256, format (Op.ofByte b.val (fun _ => 0)) = expected b.val := by
  decide +kernel

theorem payload_independent (b : Nat) (i j : Nat → U256) :
    format (Op.ofByte b i) = format (Op.ofByte b j) := by
  unfold Op.ofByte
  split <;> rfl

theorem decoded (f : Frame) :
    (Gas.opcode f).opcode.toNat = canonical (byte f) ∧
    (Gas.opcode f).size = width (byte f) ∧
    (Gas.opcode f).takes = (stack (byte f)).1 ∧
    Gas.base (Gas.opcode f) = minimum (byte f) := by
  have h : format (Gas.opcode f) = expected (byte f) := by
    simp only [Gas.opcode, Gas.Instructions.prague, Op.decode]
    rw [payload_independent _ _ (fun _ => 0)]
    exact formats ⟨byte f, UInt8.toNat_lt _⟩
  simpa only [format, expected, Prod.mk.injEq] using h

theorem arguments (f : Frame) : Gas.Ready f ↔ (stack (byte f)).1 ≤ f.stack.length := by
  rw [Gas.Ready, (decoded f).2.2.1]

theorem invalid (f : Frame) (bad : legal (byte f) = false) :
    Evm.step f Gas.limits = .halt (.failed .invalidInstruction) := by
  have h := (decoded f).1
  rw [canonical, bad] at h
  have isInvalid {o : Op} (eq : o.opcode.toNat = 254) : o = .invalid := by
    cases o <;> first | rfl | contradiction | skip
    all_goals simp [Op.opcode, UInt8.toNat_add, UInt8.toNat_ofNat] at eq <;> omega
  have op := isInvalid h
  simp only [Gas.opcode, Gas.Instructions.prague] at op
  simp [step, op, Op.kind, Frame.operate, operands?, Op.takes, Op.plan, Limits.perform]

end Omegyu.Evm.Prague
