import Omegyu.Evm.Gas.Transaction

/-!
# Transaction prices, refunds and resource bounds

The intrinsic charge uses the full calldata or init-code payload.
Access list multiplicities affect the price but not membership.

With a passing control, claiming that a payer keeps its full balance
through gas reservation broke `protected_account`.
-/

namespace Omegyu.Evm.Gas

namespace Envelope

theorem slot_access (fork : Fork) (t : Envelope) (b : Block) (w : World) (addr a : Address) (key : U256) :
    (a, key) ∈ (t.warm b w addr fork).slots ↔ ∃ keys, (a, keys) ∈ t.access ∧ key ∈ keys := by
  simp [warm, List.mem_flatMap, List.mem_map]
  grind

theorem account_access (fork : Fork) (t : Envelope) (b : Block) (w : World) (addr a : Address) :
    a ∈ (t.warm b w addr fork).accounts ↔
      a = t.sender ∨ a = addr ∨ (fork.fees.warmCoinbase ∧ a = b.coinbase) ∨
      a ∈ fork.system.precompiles ∨
      (∃ keys, (a, keys) ∈ t.access) ∨ a ∈ t.authorities ∨ t.delegation b w fork = some a := by
  cases h : fork.fees.warmCoinbase <;> simp [warm, h] <;> grind

/-- Processing a set-code transaction cannot replace an installed EIP-3541
contract or change its persistent storage. The sender may itself pay gas. -/
theorem protected_account (t : Envelope) (b : Block) (w : World) (addr : Address)
    (fork : Fork) (present : (w.account addr).code.size ≠ 0)
    (ordinary : (w.account addr).code.data[0]? ≠ some 0xef) :
    ((t.reserved b w fork).account addr).code = (w.account addr).code ∧
    ((t.reserved b w fork).account addr).storage = (w.account addr).storage ∧
    (t.sender ≠ addr → ((t.reserved b w fork).account addr).balance = (w.account addr).balance) := by
  have kept : ((t.debited b w fork).account addr).code = (w.account addr).code ∧
      ((t.debited b w fork).account addr).storage = (w.account addr).storage := by
    by_cases h : t.sender = addr <;> simp [debited, prepaid, World.account,
      Std.TreeMap.getD_insert, h, Ne.symm]
  have unchanged : (t.reserved b w fork).account addr = (t.debited b w fork).account addr :=
    Authorization.protected_account t.authorizations
      { accounts := (t.debited b w fork).accounts } addr
      (by change ((t.debited b w fork).account addr).code.size ≠ 0; rwa [kept.1])
      (by change ((t.debited b w fork).account addr).code.data[0]? ≠ some 0xef; rwa [kept.1])
  rw [unchanged]
  refine ⟨kept.1, kept.2, fun other => ?_⟩
  simp [debited, prepaid, World.account, Std.TreeMap.getD_insert, other]

theorem payload (t : Envelope) (addr : Address) (code : ByteArray) :
    let msg := t.message addr code
    msg.data.size + (if t.to.isNone then msg.code.size else 0) = t.data.size ∧
    msg.caller = t.sender ∧ msg.origin = t.sender ∧ msg.codeAddress = t.to := by
  cases h : t.to <;> simp [message, h]

end Envelope

namespace Receipt

variable {fork : Fork} {t : Envelope} (r : Receipt t fork)

include r in
theorem funded_limits : t.intrinsic fork ≤ t.gas ∧ fork.fees.floor t ≤ t.gas := by
  have bound := r.funded
  unfold Envelope.required at bound
  omega

/-- The requested limit splits into intrinsic gas, known work,
external terms and gas remaining before the refund. -/
theorem balance : r.gross + r.answer.left = t.gas := by
  have paid := r.answer.ledger.paid
  unfold Envelope.budget at paid
  unfold gross events
  have := r.funded_limits
  omega

theorem cap : fork.fees.refundQuotient * r.refund ≤ r.gross :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_left _ _)) (Nat.mul_div_le _ _)

theorem refund_le : r.refund ≤ r.gross :=
  Nat.le_trans (Nat.min_le_left _ _) (Nat.div_le_self _ _)

theorem equation :
    r.gasUsed + r.refund =
      t.intrinsic fork + r.events.known + (r.events.external.map External.used).sum +
        r.floorAdjustment := by
  have limit := r.refund_le
  have gross : r.gross = t.intrinsic fork + r.events.known + (r.events.external.map External.used).sum :=
    by rw [Receipt.gross, History.decomposition, Nat.add_assoc]
  unfold gasUsed floorAdjustment
  omega

theorem fixed (closed : r.events.external = []) (none : r.refund = 0) :
    r.gasUsed = max (fork.fees.floor t) (t.intrinsic fork + r.events.known) := by
  simp [gasUsed, gross, History.decomposition, closed, none]

theorem cost_bounds :
    r.gasUsed ≤ t.gas ∧ (fork.fees.refundQuotient - 1) * r.gross ≤
      fork.fees.refundQuotient * r.gasUsed ∧
    r.stack ≤ 1024 ∧ Memory.price r.memory + t.intrinsic fork ≤ r.gross := by
  have balance := r.balance
  obtain ⟨_, height, mem, _⟩ := r.answer.resources
  change Memory.price r.memory ≤ r.events.known at mem
  refine ⟨?_, ?_, height, ?_⟩
  · have := r.funded_limits
    unfold gasUsed
    omega
  · apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub]
    exact Nat.sub_le_sub_left r.cap _
  · rw [gross, History.decomposition]; omega

theorem stack_le {n : Nat} : r.stack ≤ n ↔ ∀ e ∈ r.events, e.height ≤ n :=
  History.peak_le

theorem memory_le {n : Nat} : r.memory ≤ n ↔ ∀ e ∈ r.events, e.size ≤ n :=
  History.peak_le

theorem fee_balance : r.fee + (t.gas - r.gasUsed) * t.tx.gasPrice.toNat = t.prepayment r.block fork := by
  have limit := r.cost_bounds.1
  unfold fee Envelope.prepayment
  rw [Nat.add_right_comm, ← Nat.add_mul, Nat.add_sub_of_le limit]

theorem unsuccessful (failed : r.success = false) (noCredit : r.authorizationRefund = 0) :
    r.refund = 0 ∧ r.gasUsed + r.answer.left = t.gas + r.floorAdjustment := by
  have zero : r.refund = 0 := by
    unfold refund
    rw [noCredit]
    unfold success at failed
    cases r with
    | mk funded answer =>
      cases answer with
      | mk l exit bill => cases exit <;> simp [Exit.journal] at *
  refine ⟨zero, ?_⟩
  have := r.balance
  unfold gasUsed floorAdjustment
  omega

theorem exhausted (failed : r.success = false) (none : r.answer.left = 0)
    (noCredit : r.authorizationRefund = 0) :
    r.gasUsed = t.gas := by
  have := (r.unsuccessful failed noCredit).2
  have := r.cost_bounds.1
  omega

end Receipt

theorem insufficient {fork : Fork} (oracle : Oracle fork) (t : Envelope) (b : Block) (w : World)
    (short : t.gas < t.required fork) : transact oracle t b w = .error .intrinsic := by
  simp only [transact, dite_eq_right (Nat.not_le.mpr short)]
  rfl

end Omegyu.Evm.Gas
