import Omegyu.Evm.Gas.Transaction.Law

/-!
# Receipt specification

The envelope price counts bytes by multiplicity and charges each listed
address and key, even if the corresponding access is already warm.
Refund maximality and the balance equation determine the final bill.
-/

namespace Omegyu.Evm.Fork

open Gas

structure Billing (rules : TransactionSpec) (t : Envelope) (limit use left earned refund : Nat) : Prop where
  balance : use = max (rules.floor t) (limit - left - refund)
  maximal : ∀ n, n ≤ refund ↔ n ≤ earned ∧ rules.refundQuotient * n ≤ limit - left

theorem Billing.unique {rules : TransactionSpec} {t : Envelope}
    {limit use left earned refund use' refund' : Nat}
    (x : Billing rules t limit use left earned refund) (y : Billing rules t limit use' left earned refund') :
    use = use' ∧ refund = refund' := by
  have le := (y.maximal _).mpr ((x.maximal _).mp (Nat.le_refl _))
  have ge := (x.maximal _).mpr ((y.maximal _).mp (Nat.le_refl _))
  have := x.balance
  have := y.balance
  omega

variable {t : Envelope} {fork : Fork}

def earned (r : Receipt t fork) : Nat :=
  match r.answer.result with
  | .returned _ _ j => ((r.authorizationRefund : Int) + j.refund).toNat
  | _ => r.authorizationRefund

theorem billing (r : Receipt t fork) :
    Billing fork.fees t t.gas r.gasUsed r.answer.left (earned r) r.refund := by
  have eq := r.balance
  constructor
  · unfold Receipt.gasUsed
    rw [← eq, Nat.add_sub_cancel]
  · have credit : ((r.authorizationRefund : Int) + (r.answer.result.journal {}).refund).toNat = earned r := by
      cases r with
      | mk _ answer =>
        cases answer with
        | mk _ e _ => cases e <;> simp [Exit.journal, earned]
    intro n
    rw [Receipt.refund, credit, ← eq, Nat.add_sub_cancel, Nat.le_min,
      Nat.le_div_iff_mul_le fork.fees.positive, Nat.mul_comm n, and_comm]

theorem receipt (r : Receipt t fork) :
    r.gasUsed + r.refund =
      fork.fees.intrinsic t + r.events.known + (r.events.external.map External.used).sum +
        r.floorAdjustment ∧
    Billing fork.fees t t.gas r.gasUsed r.answer.left (earned r) r.refund ∧
    r.fee = r.gasUsed * t.tx.gasPrice.toNat +
      fork.fees.blobGas * t.tx.blobHashes.length * r.block.blobbasefee.toNat :=
  ⟨by rw [← show t.intrinsic fork = fork.fees.intrinsic t from fork.rules.intrinsic_eq t]
      exact r.equation, billing r, rfl⟩

end Omegyu.Evm.Fork
