import Omegyu.Check.Reduction
import Omegyu.Evm.Gas.Usage

/-!
# Symbolic bill for a contract that ends in a call

This caller sends no value and ignores return data. The callee is
assumed to return successfully without any effects on the journal.
-/

namespace Tests.Gas.External

open Omegyu Evm Evm.Gas

def tx : Envelope := { sender := 21, to := some 22, gas := 100000 }

/-- PUSH0 × 5, PUSH1 42, PUSH2 50000, CALL, STOP. -/
def world : World := World.installCode {} 22
  ⟨#[0x5f,0x5f,0x5f,0x5f,0x5f,0x60,42,0x61,0xc3,0x50,0xf1,0]⟩

def charge (used : Nat) : Oracle := fun {g} r =>
  some ⟨g - used, .returned .empty r.world r.journal, Nat.sub_le _ _⟩

theorem price (x : Nat) (fits : x ≤ 50000) :
    measure (charge x) tx {} world =
      some { gasUsed := 23616 + x, stack := 7, memory := 0, external := [⟨42, 50000, x, fits⟩] } := by
  let billed := 50000 - (50000 - x)
  have external : billed = x := by unfold billed; omega
  let total := 21000 + [2,2,2,2,2,3,3,2600,billed,0].sum
  have eq : measure (charge x) tx {} world =
      some { gasUsed := max 21000 (total - min (total / 5) 0),
             floorAdjustment := 21000 - (total - min (total / 5) 0),
             stack := 7, memory := 0, refund := min (total / 5) 0,
             external := [⟨42, 50000, billed, Nat.sub_le _ _⟩] } := by
    kernel_rfl
  rw [eq]
  simp [total, external]
  omega

end Tests.Gas.External
