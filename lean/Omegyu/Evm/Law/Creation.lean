import Omegyu.Evm.Creation
import Omegyu.Evm.Law.Like

/-!
# Constructor entry and rollback

An attempted deployment that reaches the destination check consumes
exactly one nonce. The balance and storage changes belong to the child
frame, so reverting it leaves only that nonce change.

Isolated changes rejected by the proofs, with a passing control:

| Change | Rejected by |
|---|---|
| Reset the creator account when its nonce is full | `beginCreation_full` |
| Consume a nonce on insufficient balance | `beginCreation_unfunded` |
| Increment twice | `bump_nonce` |
| Return the original world on a collision | `beginCreation_collision` |
| Discard the destination's balance | `beginCreation_enter` |
| Reset the account when installing its code | `installCode_account` |
| Resume in the child world on depth failure | `create_depth` |
| Discard revert data | `create_revert` |
| Keep the child's effects on a fault | `create_fault` |
| Allow 24577 bytes or forbid 0xfe instead of 0xef | `create_rejected` |
| Push one or expose the runtime as returndata | `create_success` |
| Run the init code on refusal | `create_refused` |
| Pass the grandparent as caller | `create_context` |
-/

namespace Omegyu.Evm.World

variable {w : World} {sender target : Address} {value : U256}

theorem beginCreation_full (full : (w.account sender).nonce = -1) :
    w.beginCreation sender target value = .refused w := by
  simp [beginCreation, full]

theorem beginCreation_unfunded (short : (w.account sender).balance < value) :
    w.beginCreation sender target value = .refused w := by
  by_cases full : (w.account sender).nonce = -1
  · exact beginCreation_full full
  simp only [beginCreation, dite_eq_right full, transfer, bump, account_insert, ↓reduceIte, short]

/-- Reserving the next nonce is exact natural-number addition. -/
theorem bump_nonce (room : (w.account sender).nonce ≠ -1) :
    ((w.bump sender room).account sender).nonce.toNat = (w.account sender).nonce.toNat + 1 := by
  have notMax : (w.account sender).nonce.toNat ≠ 18446744073709551615 := by
    intro h
    exact room (BitVec.eq_of_toNat_eq h)
  have bound := (w.account sender).nonce.isLt
  simp only [bump, account_insert, ↓reduceIte, BitVec.toNat_add,
    show (1 : BitVec 64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

/-- A collision consumes a nonce but moves no funds and runs no constructor. -/
theorem beginCreation_collision (room : (w.account sender).nonce ≠ -1)
    (funded : value ≤ (w.account sender).balance)
    (occupied : (w.account target).nonce ≠ 0 ∨ (w.account target).code.size ≠ 0) :
    w.beginCreation sender target value = .refused (w.bump sender room) := by
  simp only [beginCreation, dite_eq_right room, transfer, bump, account_insert, ↓reduceIte,
    BitVec.not_lt.mpr funded, occupied]

/-- A fresh address may already have ether. Before any constructor
instructions, it has that ether plus the endowment and nonce one.
The creator pays the endowment only in the child's initial world. -/
theorem beginCreation_enter (room : (w.account sender).nonce ≠ -1)
    (funded : value ≤ (w.account sender).balance) (other : sender ≠ target)
    (unused : (w.account target).nonce = 0) (empty : (w.account target).code.size = 0) :
    ∃ initial, w.beginCreation sender target value = .enter (w.bump sender room) initial ∧
      (initial.account target).nonce = 1 ∧ (initial.account target).code = .empty ∧
      (initial.account target).balance = (w.account target).balance + value ∧
      (initial.account sender).balance = (w.account sender).balance - value ∧
      (initial.account sender).nonce.toNat = (w.account sender).nonce.toNat + 1 ∧
      ∀ k, initial.sload target k = 0 := by
  have nonce := bump_nonce room
  simp only [bump, account_insert, ↓reduceIte] at nonce
  simp only [beginCreation, dite_eq_right room, transfer, bump, account_insert, ↓reduceIte,
    BitVec.not_lt.mpr funded, unused, empty, ne_eq, not_true_eq_false, or_self]
  refine ⟨_, rfl, ?_⟩
  simp only [account] at nonce
  simp only [newborn, sload, account, Std.TreeMap.getD_insert, Std.LawfulEqCmp.compare_eq_iff_eq, other,
    Ne.symm other, ↓reduceIte, nonce]
  simp

/-- Installing runtime code leaves the account's constructor effects intact. -/
theorem installCode_account (w : World) (a : Address) (code : ByteArray) :
    (w.installCode a code).account a = { w.account a with code } := by
  simp [installCode, account_insert]

end Omegyu.Evm.World

namespace Omegyu.Evm.Scene

variable {s : Scene} {target : Address} {rollback initial after : World} {code : ByteArray}

/-- Depth failure precedes even the nonce charge for a collision. -/
theorem create_depth (start : Creation.Start) :
    s.afterCreate target start (.failed .callDepth) after =
      (0, { s with returndata := .empty }) := rfl

/-- The constructor's error bytes are available without any child effects. -/
theorem create_revert (data : ByteArray) :
    s.afterCreate target (.enter rollback initial) (.reverted data) after =
      (0, { s with world := rollback, returndata := data }) := rfl

theorem create_fault {fault : Fault} (entered : fault ≠ .callDepth) :
    s.afterCreate target (.enter rollback initial) (.failed fault) after =
      (0, { s with world := rollback, returndata := .empty }) := by
  cases fault <;> first | rfl | contradiction

theorem create_rejected (invalid : 24576 < code.size ∨ code.data[0]? = some 0xef) :
    s.afterCreate target (.enter rollback initial) (.returned code) after =
      (0, { s with world := rollback, returndata := .empty }) := by
  simp only [afterCreate, gt_iff_lt, invalid, ↓reduceIte]

/-- The creator gets the address and no reply bytes. Installing code
preserves the constructor's account fields, other accounts and logs. -/
theorem create_success (fits : code.size ≤ 24576) (allowed : code.data[0]? ≠ some 0xef) :
    let (word, next) := s.afterCreate target (.enter rollback initial) (.returned code) after
    word = target.toWord ∧ next.returndata = .empty ∧ next.memory = s.memory ∧
      next.world.logs = after.logs ∧ next.world.transient = after.transient ∧
      next.world.account target = { after.account target with code } ∧
      ∀ other, target ≠ other → next.world.account other = after.account other := by
  simp only [afterCreate, gt_iff_lt, Nat.not_lt.mpr fits, allowed, or_self, ↓reduceIte, true_and]
  refine ⟨rfl, rfl, World.installCode_account _ _ _, ?_⟩
  intro other different
  simp only [World.installCode, World.account_insert, different, ↓reduceIte]

end Omegyu.Evm.Scene

namespace Omegyu.Evm.Effect

variable {parent : Message} {s : Scene} {value : U256} {init : ByteArray}
  {salt : Option U256} {rollback initial : World}

/-- Refusal never evaluates the child, even if it would exhaust its
fuel. Depth takes precedence over the nonce cost of a collision. -/
theorem create_refused (refused : s.world.beginCreation parent.self
    (Creation.address parent.self (s.world.account parent.self).nonce init salt) value =
      .refused rollback) (depth : Nat) (callee : Unit → Result) :
    match Effect.create parent s value init salt with
    | .invoke msg w resume =>
      ∃ o u, answer none depth msg w callee = .ok (o, u) ∧
        resume o u = (0, { s with
          returndata := .empty
          world := if callDepth ≤ depth then s.world else rollback })
    | _ => False := by
  simp only [Effect.create, refused, answer]
  split <;> exact ⟨_, _, rfl, rfl⟩

/-- A constructor runs at the derived address with the endowment,
empty calldata and the same transaction as its parent. -/
theorem create_context {target : Address}
    (addr : Creation.address parent.self (s.world.account parent.self).nonce init salt = target)
    (start : s.world.beginCreation parent.self target value = .enter rollback initial) :
    match Effect.create parent s value init salt with
    | .invoke msg w _ =>
      w = initial ∧ msg.self = target ∧ msg.code = init ∧ msg.caller = parent.self ∧
      msg.origin = parent.origin ∧ msg.tx = parent.tx ∧ msg.value = value ∧
      msg.data.size = 0 ∧ msg.static = false
    | _ => False := by
  simp [Effect.create, addr, start]

end Omegyu.Evm.Effect
