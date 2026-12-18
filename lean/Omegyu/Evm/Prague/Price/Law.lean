import Omegyu.Evm.Prague.Format.Law
import Omegyu.Evm.Prague.Price

/-!
# Agreement with Prague charges for every decoded instruction
-/

namespace Omegyu.Evm.Prague

open Gas

theorem low_address (x : U256) : Address.ofWord x = destination x := by
  apply BitVec.eq_of_toNat_eq
  simp [Address.ofWord, destination, BitVec.truncate]

theorem dead (a : Account) : a.dead = true ↔ empty a := by
  simp [Account.dead, empty]
  grind

theorem write_cost (o c v : U256) : 100 + Store.premium o c v = write o c v := by
  unfold Store.premium write
  grind

theorem write_refund (o c v : U256) : Store.refund o c v = credit o c v := by
  unfold Store.refund credit
  grind

theorem push (n : Fin 33) (v : U256) :
    category (Op.push n v).opcode.toNat = 0 := by
  simp [category, Op.opcode, UInt8.toNat_add, UInt8.toNat_ofNat]
  split <;> omega

theorem dup (n : Fin 16) : category (Op.dup n).opcode.toNat = 0 := by
  simp [category, Op.opcode, UInt8.toNat_add, UInt8.toNat_ofNat]
  split <;> omega

theorem swap (n : Fin 16) : category (Op.swap n).opcode.toNat = 0 := by
  simp [category, Op.opcode, UInt8.toNat_add, UInt8.toNat_ofNat]
  split <;> omega

theorem log (n : Fin 5) : category (Op.log n).opcode.toNat = 0xa0 := by
  simp [category, Op.opcode, UInt8.toNat_add, UInt8.toNat_ofNat]
  split <;> first | omega | split <;> omega

def terms (o : Op) (arg : Nat → U256) (w : World) (j : Journal) (f : Frame) : Variable :=
  (tariff o).variableCost w f j fun i _ => arg i

private theorem account (j : Journal) (a : Address) :
    100 + accountPremium j a = access j a := by
  unfold accountPremium access
  split <;> rfl

theorem delegation_cost (w : World) (j : Journal) (a : Address) :
    delegationCharge w j a = lookupCost w j a := by
  unfold delegationCharge lookupCost
  cases delegationTarget (w.account a).code
  · rfl
  simp only [accountPremium, Journal.account]
  split <;> rfl

theorem gross_charge (o : Op) (x : Nat → U256) (w : World) (j : Journal) (f : Frame) :
    let v := terms o x w j f
    base o + v.extra + v.action.stipend = charge (category o.opcode.toNat) (base o) x w j f := by
  cases o <;> first | rfl | skip
  case push => rw [push]; rfl
  case dup => rw [dup]; rfl
  case swap => rw [swap]; rfl
  case log => rw [log]; rfl
  all_goals
    simp only [terms, tariff, Tariff.variableCost, low_address, base, Tariff.base]
    try rw [show (100 : Nat) + _ + _ = _ from (message_price ..).2]
  all_goals
    simp [Op.opcode, category, charge, rounded, words, Action.stipend, account, delegation_cost,
      original, Journal.initial, Nat.mul_add, ← dead]
  case sstore => rw [← write_cost]; omega
  case extcodecopy => rw [← account]; omega
  case sload => split <;> rfl
  case exp => unfold significantBytes; rfl
  all_goals first | rfl | omega

/-- A debit is only a change of gas, never a storage write. A call may
warm both the addressed account and the code account. -/
structure JournalEffect (b : Nat) (x : Nat → U256) (w : World) (j : Journal)
    (f : Frame) (out : Journal) : Prop where
  accounts : ∀ a, a ∈ out.accounts ↔ a ∈ j.accounts ∨ touched b x = some a ∨ delegated b x f.world = some a
  slots : ∀ a k, (a, k) ∈ out.slots ↔ (a, k) ∈ j.slots ∨ key b f.msg.self x = some (a, k)
  credit : out.refund = j.refund + refund b x w j f
  created : out.created = j.created
  deletions : out.deletions = j.deletions

private theorem unchanged {b : Nat} {x : Nat → U256} (no : touched b x = none)
    (off : b ≠ 0x54) (write : b ≠ 0x55) (w : World) (j : Journal) (f : Frame) :
    JournalEffect b x w j f j := by
  have noKey : key b f.msg.self x = none := by unfold key; split <;> first | rfl | contradiction
  have single : delegated b x f.world = none := by
    unfold delegated
    split <;> first | rfl | contradiction
  constructor <;> simp [no, noKey, refund, write, single]

theorem journal_effect (o : Op) (x : Nat → U256) (w : World) (j : Journal) (f : Frame) :
    JournalEffect (category o.opcode.toNat) x w j f (terms o x w j f).journal := by
  cases o
  all_goals try first | rw [push] | rw [dup] | rw [swap] | rw [log]
  all_goals try exact unchanged rfl (by decide) (by decide) _ _ _
  all_goals
    simp only [terms, tariff, Tariff.variableCost, message, low_address]
    constructor
  all_goals
    first
    | exact rfl
    | intro a
      first | rw [Journal.account] | rw [Journal.code_access]
      simp [Op.opcode, category, touched, delegated, eq_comm, or_comm]
    | intro a k
      rw [Journal.slot]
      simp [Op.opcode, category, key, eq_comm, or_comm]
    | simp [Op.opcode, category, key, touched, delegated, refund, write_refund, Journal.initial, original,
        Journal.touchCode, Journal.touch, Journal.touchSlot]
  all_goals intros; repeat' first | rfl | split

/-- The request word is capped by the caller after all upfront charges.
Only CALL and CALLCODE can transfer an extra stipend to the child. -/
def action (b : Nat) (x : Nat → U256) : Action :=
  match b with
  | 0xf1 | 0xf2 => .call (x 0).toNat (decide (x 2 ≠ 0))
  | 0xf4 | 0xfa => .call (x 0).toNat false
  | 0xf0 | 0xf5 => .create (x 0)
  | 0xff => .destroy (destination (x 0))
  | _ => .plain

theorem controls (o : Op) (x : Nat → U256) (w : World) (j : Journal) (f : Frame) :
    let v := terms o x w j f
    let b := category o.opcode.toNat
    v.action = action b x ∧ v.minimum = if b = 0x55 then 2301 else 0 := by
  cases o
  all_goals try first | rw [push] | rw [dup] | rw [swap] | rw [log]
  all_goals first | exact ⟨rfl, rfl⟩ |
    simp [terms, tariff, Tariff.variableCost, low_address, category, Op.opcode, action,
      bne_iff_ne]

variable {f : Frame} {w : World} {j : Journal}

theorem quoted_terms (q : Quote w j f) :
    q.terms = terms (opcode f) (word f.stack) w j f := by
  simp only [Quote.terms, variableCost, terms, Instructions.prague]
  congr 1
  funext i h
  simp [word, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le h q.ready)]

def classOf (f : Frame) : Nat := category (canonical (byte f))

def price (w : World) (j : Journal) (f : Frame) : Nat :=
  charge (classOf f) (minimum (byte f)) (word f.stack) w j f

theorem upfront (q : Quote w j f) :
    q.upfront = price w j f + q.expansion.gas := by
  unfold Quote.upfront Quote.own price classOf
  rw [show Instructions.prague.base = Gas.base from rfl]
  rw [quoted_terms, ← (decoded f).1, ← (decoded f).2.2.2, Nat.add_right_comm,
      gross_charge]

theorem accesses (q : Quote w j f) :
    JournalEffect (classOf f) (word f.stack) w j f q.terms.journal := by
  rw [classOf, ← (decoded f).1, quoted_terms]
  exact journal_effect ..

theorem threshold (q : Quote w j f) :
    q.terms.minimum = if classOf f = 0x55 then 2301 else 0 := by
  rw [quoted_terms, classOf, ← (decoded f).1]
  exact (controls ..).2

theorem admission (q : Quote w j f) (gas : Nat) :
    q.required ≤ gas ↔
      price w j f + q.expansion.gas ≤ gas ∧ (classOf f = 0x55 → 2300 < gas) := by
  rw [Quote.required, upfront, threshold]
  split <;> omega

end Omegyu.Evm.Prague
