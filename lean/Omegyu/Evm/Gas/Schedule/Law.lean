import Omegyu.Evm.Gas.Schedule
import Omegyu.Evm.Gas.Memory.Law

/-!
# Prague pricing laws

Each warm write costs 100 plus the change in a potential, before the
transaction-wide refund cap. This gives a closed form for any sequence
of writes to one slot. The gross charge and refund must still be
tracked separately to decide whether execution can proceed.
-/

namespace Omegyu.Evm.Gas

theorem significantBytes_le {x n : Nat} : significantBytes x ≤ n ↔ x < 256 ^ n := by
  by_cases h : x = 0
  · simp [h, significantBytes, Nat.pow_pos]
  rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.log2_lt h, significantBytes, ite_eq_right h]
  omega

theorem words_le {n b : Nat} : words b ≤ n ↔ b ≤ n * 32 := by unfold words; omega

namespace Store

def potential (original value : U256) : Int :=
  if value = original then 0 else if original = 0 then 19900 else if value = 0 then -2000 else 2800

theorem change (o c v : U256) :
    (premium o c v : Int) - refund o c v = potential o v - potential o c := by
  unfold premium refund potential
  grind

/-- The two components are aggregated independently. The final value
is specified by the last write, even for a fragment starting dirty. -/
def charges (o c : U256) : List U256 → Nat × Int
  | [] => (0, 0)
  | v :: vs =>
    let rest := charges o v vs
    (100 + premium o c v + rest.1, refund o c v + rest.2)

theorem net (o c : U256) (vs : List U256) :
    ((charges o c vs).1 : Int) - (charges o c vs).2 =
      100 * (vs.length : Int) + potential o (vs.getLast?.getD c) - potential o c := by
  induction vs generalizing c with
  | nil => simp [charges]
  | cons v vs ih =>
    have h := change o c v
    have last : (v :: vs).getLast?.getD c = vs.getLast?.getD v := by
      cases vs with
      | nil => rfl
      | cons x xs =>
        rw [List.getLast?_eq_some_getLast (by simp), List.getLast?_eq_some_getLast (by simp)]
        rfl
    simp only [charges, last, List.length_cons, Int.natCast_add, Int.natCast_one]
    have := ih v
    omega

end Store

variable {w : World} {j : Journal} {f : Frame}

theorem Journal.account (j : Journal) (a b : Address) :
    b ∈ (j.touch a).accounts ↔ b = a ∨ b ∈ j.accounts := by
  unfold touch
  split <;> simp_all <;> grind

theorem Journal.slot (j : Journal) (a b : Address) (k l : U256) :
    (b, l) ∈ (j.touchSlot a k).slots ↔ (b = a ∧ l = k) ∨ (b, l) ∈ j.slots := by
  unfold touchSlot
  split <;> simp_all <;> grind

/-- A read followed by a write pays the same cold surcharge as a
direct write, irrespective of the values. -/
theorem read_write (w : World) (f : Frame) (j : Journal) (a : Args 2) :
    let read := Tariff.load.variableCost w f j (fun i h => a i (by omega))
    let write := Tariff.store.variableCost w f read.journal a
    let direct := Tariff.store.variableCost w f j a
    100 + read.extra + write.extra =
      direct.extra + (if (f.msg.self, a 0 (by decide)) ∈ j.slots then 100 else 0) ∧
    write.journal.refund = direct.journal.refund := by
  simp only [Tariff.variableCost, Journal.slot, true_or, and_self, ite_true]
  unfold Journal.initial Journal.touchSlot
  split <;> simp_all <;> omega

theorem store_price (w : World) (f : Frame) (j : Journal) (a : Args 2) :
    let key := a 0 (by decide)
    let v := a 1 (by decide)
    let o := j.initial w f.msg.self key
    let c := f.world.sload f.msg.self key
    let write := Tariff.store.variableCost w f j a
    write.minimum = 2301 ∧
    (f.msg.self, key) ∈ write.journal.slots ∧
    (100 + (write.extra : Int)) - (write.journal.refund - j.refund) =
      (if (f.msg.self, key) ∈ j.slots then 100 else 2200) +
        Store.potential o v - Store.potential o c := by
  dsimp only
  have := Store.change (j.initial w f.msg.self (a 0 (by decide)))
    (f.world.sload f.msg.self (a 0 (by decide))) (a 1 (by decide))
  simp only [Tariff.variableCost, Journal.slot, true_and, true_or, and_self, Int.natCast_add]
  split <;> omega

theorem Journal.code_access (j : Journal) (target a : Address) (d : Option Address) :
    a ∈ (j.touchCode target d).accounts ↔
      a ∈ j.accounts ∨ some target = some a ∨ d = some a := by
  cases d <;> simp [touchCode, account] <;> grind

/-- The stipend and retained fee together recover the protocol's full
value charge, even if the child later returns its entire grant. -/
theorem message_price (w : World) (j : Journal) (addr : Address) (gas : Nat)
    (value : U256) (canCreate : Bool) :
    let m := message w j addr gas value canCreate
    addr ∈ m.journal.accounts ∧
    100 + m.extra + m.action.stipend =
      (if addr ∈ j.accounts then 100 else 2600) + delegationCharge w j addr +
      (if value = 0 then 0 else 9000) +
      (if value ≠ 0 ∧ canCreate ∧ (w.account addr).dead then 25000 else 0) := by
  simp only [message, Journal.code_access, true_or, or_true, true_and, Bool.and_eq_true]
  by_cases v : value = 0 <;> simp [v, accountPremium, Action.stipend] <;> grind

theorem zero_base (op : Op) :
    base op = 0 ↔ op = .stop ∨ op = .return ∨ op = .revert ∨ op = .invalid := by
  cases op <;> simp [base, tariff, Tariff.base] <;> split <;> decide

theorem Quote.free_halts (q : Quote w j f) (free : q.own = 0) :
    ∃ out, step f limits = .halt out := by
  have zero : base (opcode f) = 0 := by
    change base (opcode f) + _ + _ = 0 at free
    omega
  rcases (zero_base _).mp zero with h | h | h | h <;>
    simp only [opcode, Instructions.prague] at h <;> simp only [step, h, Op.kind, Frame.operate, operands?, Op.takes]
  all_goals
    rcases f.stack with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
      simp [Op.plan, Limits.perform, limits, Limits.allows] <;> exact ⟨_, rfl⟩

theorem Quote.within {i : Instructions} (q : Quote w j f i) {gas : Nat} (ok : q.required ≤ gas) :
    q.upfront ≤ gas ∧ q.terms.minimum ≤ gas ∧ q.expansion.gas ≤ gas := by
  unfold required upfront own at *
  omega

end Omegyu.Evm.Gas
