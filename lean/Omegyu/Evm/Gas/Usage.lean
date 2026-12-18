import Omegyu.Evm.Gas.Transaction.Law

/-!
# Concrete transaction claims

A small decidable projection for stating resource theorems. Failure
with a bill differs from a rejected envelope or missing external input.
Use `transact` directly to inspect a rejection or the resulting world.
-/

namespace Omegyu.Evm.Gas

structure Usage where
  gasUsed : Nat
  stack : Nat
  memory : Nat
  success : Bool := true
  refund : Nat := 0
  floorAdjustment : Nat := 0
  external : List External := []
  deriving DecidableEq, Repr

def Receipt.usage {fork : Fork} {t : Envelope} (r : Receipt t fork) : Usage :=
  { gasUsed := r.gasUsed, stack := r.stack, memory := r.memory
    success := r.success, refund := r.refund, floorAdjustment := r.floorAdjustment
    external := r.events.external }

def measure {fork : Fork} (oracle : Oracle fork) (t : Envelope) (b : Block) (w : World) : Option Usage :=
  (transact oracle t b w).toOption.map Receipt.usage

variable {fork : Fork} {oracle : Oracle fork} {t : Envelope} {b : Block} {w : World} {u : Usage}

/-- Recover the execution behind a concrete claim. Both peaks are
least upper bounds, including every recursively interpreted child. -/
theorem measured (h : measure oracle t b w = some u) :
    ∃ r, transact oracle t b w = .ok r ∧ r.success = u.success ∧
      r.gasUsed = u.gasUsed ∧ r.refund = u.refund ∧
      r.events.external = u.external ∧ r.floorAdjustment = u.floorAdjustment ∧
      u.gasUsed + u.refund =
        t.intrinsic fork + r.events.known + (u.external.map External.used).sum + u.floorAdjustment ∧
      (∀ n, u.stack ≤ n ↔ ∀ e ∈ r.events, e.height ≤ n) ∧
      (∀ n, u.memory ≤ n ↔ ∀ e ∈ r.events, e.size ≤ n) := by
  unfold measure at h
  cases eq : transact oracle t b w with
  | error => simp [eq, Except.toOption] at h
  | ok r =>
    rw [eq] at h
    have same : r.usage = u := Option.some.inj h
    subst u
    exact ⟨r, rfl, rfl, rfl, rfl, rfl, rfl, r.equation, fun _ => r.stack_le, fun _ => r.memory_le⟩

end Omegyu.Evm.Gas
