import Omegyu.Evm.Gas.Call
import Omegyu.Evm.Law.Creation

/-!
# Call boundaries, creation and deletion
-/

namespace Omegyu.Evm.Gas

variable {w : World} {j : Journal} {f : Frame} {g l d : Nat} {sub : Subcall}

theorem collision (depth : d < callDepth) {amount : U256}
    (room : (f.world.account f.msg.self).nonce ≠ -1)
    (funded : amount ≤ (f.world.account f.msg.self).balance)
    (occupied : (f.world.account sub.msg.self).nonce ≠ 0 ∨
      (f.world.account sub.msg.self).code.size ≠ 0) :
    enter g w d f j (.create amount) sub = .collision (j.touch sub.msg.self) := by
  have changed : ((f.world.bump f.msg.self room).account f.msg.self).nonce ≠
      (f.world.account f.msg.self).nonce := by
    intro eq
    have := World.bump_nonce room
    rw [eq] at this
    omega
  simp [enter, Nat.not_le.mpr depth, World.beginCreation_collision room funded occupied, changed]

theorem unfunded {amount : U256} (short : (f.world.account f.msg.self).balance < amount) :
    enter g w d f j (.create amount) sub = .refused := by
  simp [enter, World.beginCreation_unfunded short]

theorem depth_refusal (deep : callDepth ≤ d) (a : Action) :
    enter g w d f j a sub = .refused := by simp [enter, deep]

theorem creation_entry (depth : d < callDepth) {amount : U256} {back initial : World}
    (ok : f.world.beginCreation f.msg.self sub.msg.self amount = .enter back initial) :
    ∃ r rollback, enter g w d f j (.create amount) sub = .run r rollback ∧
      sub.msg.self ∈ rollback.accounts ∧ rollback.refund = j.refund ∧ rollback.slots = j.slots ∧
      sub.msg.self ∈ r.journal.created ∧ (∀ k, r.journal.initial w sub.msg.self k = 0) := by
  simp only [enter, ite_eq_right (Nat.not_le.mpr depth), ok]
  refine ⟨_, _, rfl, ?_⟩
  simp [Journal.initial, Journal.touch]
  split <;> simp_all

theorem destroy_other (self target : Address) (ne : self ≠ target) :
    let (after, journal) := destroy w j self target
    (after.account self).balance = 0 ∧
    (after.account target).balance = (w.account target).balance + (w.account self).balance ∧
    (after.account self).code = (w.account self).code ∧
    (self ∈ journal.deletions ↔ self ∈ j.created ∨ self ∈ j.deletions) := by
  simp [destroy, World.credit, World.account, Std.TreeMap.getD_insert,
    Std.LawfulEqCmp.compare_eq_iff_eq, ne, Ne.symm ne]
  split <;> simp_all

theorem destroy_self (self : Address) :
    ((destroy w j self self).1.account self).balance =
      if self ∈ j.created then 0 else (w.account self).balance := by
  by_cases fresh : self ∈ j.created <;>
    simp [destroy, fresh, World.credit, World.account]

theorem deposit_cost (code : ByteArray) (b : Ledger g l 0) (valid : code.size ≤ 24576)
    (first : code.data[0]? ≠ some 0xef) (room : code.size * 200 ≤ l) :
    let endState := Answer.deposit ⟨l, .returned code w j, b⟩
    endState.left + code.size * 200 = l ∧
    endState.ledger.events.gross = b.events.gross + code.size * 200 ∧
    endState.result.world {} = w := by
  have paid : Answer.deposit ⟨l, .returned code w j, b⟩ =
      ⟨l - code.size * 200, .returned code w j, b.finish (Nat.sub_le _ _)⟩ := by
    simp [Answer.deposit, Nat.not_lt.mpr valid, first, depositPerByte, room]
  rw [paid]
  simp [Exit.world, Ledger.finish, History.gross, Event.charge, Event.known]
  omega

theorem deposit_failure (code : ByteArray) (b : Ledger g l 0)
    (bad : 24576 < code.size ∨ code.data[0]? = some 0xef ∨ l < code.size * 200) :
    let endState := Answer.deposit ⟨l, .returned code w j, b⟩
    endState.left = 0 ∧ ∀ rollback, endState.result.journal rollback = rollback := by
  have fail : ∃ why, Answer.deposit ⟨l, .returned code w j, b⟩ =
      ⟨0, .failed why, b.finish (Nat.zero_le l)⟩ := by
    simp only [Answer.deposit]
    split
    · exact ⟨_, rfl⟩
    · refine ⟨.outOfGas, ?_⟩
      rw [ite_eq_right (show ¬code.size * depositPerByte ≤ l by unfold depositPerByte; grind)]
  obtain ⟨_, eq⟩ := fail
  rw [eq]
  exact ⟨rfl, fun _ => rfl⟩

theorem foreign_cost (r : Reply g) (a : Address) :
    let b := (r.answer a).ledger
    b.events.known = 0 ∧ b.events.gross = g - r.left ∧ b.events.peak Event.height = 0 ∧
      b.events.peak Event.size = 0 := by
  simp [Reply.answer, Ledger.outside, History.gross, History.peak, History.known,
    Event.charge, Event.known, Event.height, Event.size]

end Omegyu.Evm.Gas
