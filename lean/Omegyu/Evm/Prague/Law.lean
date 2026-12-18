import Omegyu.Evm.Prague.Memory.Law
import Omegyu.Evm.Prague.Stack
import Omegyu.Evm.Gas.Instruction

/-!
# Resource agreement for a decoded Prague instruction

The specification fixes the amount before call forwarding, the
admission test, the journal, the active words and the height of
each successor. It applies even if no successor exists. An exceptional
halt then consumes any residual gas in this frame.
-/

namespace Omegyu.Evm.Prague

open Gas

def debit (w : World) (j : Journal) (f : Frame) : Nat :=
  price w j f + (cost (peakBytes f) - cost f.memory.bytes.size)

def Affordable (w : World) (j : Journal) (f : Frame) (gas : Nat) : Prop :=
  debit w j f ≤ gas ∧ (byte f = 0x55 → 2300 < gas)

def request (f : Frame) := action (classOf f) (word f.stack)

/-- The price and the continuation agree with the raw byte, even
when a caller supplies an alternative proof-carrying expansion. -/
structure Agreement {w : World} {j : Journal} {f : Frame} (q : Quote w j f) : Prop where
  charge : q.upfront = debit w j f
  admission : ∀ g, q.required ≤ g ↔ Affordable w j f g
  journal : JournalEffect (classOf f) (word f.stack) w j f q.terms.journal
  control : q.terms.action = request f
  allocation : q.expansion.size = (peakBytes f + 31) / 32
  memory : MemoryAfter ((peakBytes f + 31) / 32) (step f limits)
  stack : Leaves (height f) (step f limits)

variable {w : World} {j : Journal} {f : Frame}

private theorem store_byte (f : Frame) : classOf f = 0x55 ↔ byte f = 0x55 := by
  have all : ∀ b : Fin 256, category (canonical b.val) = 0x55 ↔ b.val = 0x55 := by decide +kernel
  exact all ⟨byte f, UInt8.toNat_lt _⟩

theorem instruction (q : Quote w j f) (h : Height f) : Agreement q := by
  have delta : debit w j f = price w j f + q.expansion.gas := by
    have := expansion q
    unfold debit
    omega
  refine ⟨(upfront q).trans delta.symm, ?_, accesses q, ?_, allocation q, ?_, height_step f h⟩
  · intro g
    rw [admission, Affordable, delta, store_byte]
  · rw [quoted_terms, request, classOf, ← (decoded f).1]
    exact (controls ..).1
  · rw [← allocation q]
    have same := q.successors h
    have eq (t : Frame) (cost : Memory.price (active f) + q.expansion.gas = Memory.price (active t)) :
        active t = q.expansion.size := by
      have matchPrice : Memory.price q.expansion.size = Memory.price (active t) :=
        q.expansion.paid.symm.trans cost
      exact Nat.le_antisymm
        (Memory.price_le.mp (Nat.le_of_eq matchPrice.symm))
        (Memory.price_le.mp (Nat.le_of_eq matchPrice))
    cases e : step f limits <;> rw [e] at same
    · exact eq _ same.2
    · trivial
    · exact fun o u => eq _ (same o u).2

end Omegyu.Evm.Prague
