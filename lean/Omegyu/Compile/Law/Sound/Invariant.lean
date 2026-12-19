import Omegyu.Compile.Law.Sound.Transitions
import Omegyu.Logic.Invariant

/-!
# Invariants of deployed accounts

The balance comes from the settled EVM account. Persistent fields come
from the source execution and `Resident` relates them to the installed
code and the covered physical slots. A failed call restores the prior
balance and fields before fee settlement.

Each change below failed at the named proof. The unchanged controls passed.

| Change | Rejecting proof |
| --- | --- |
| Add one wei to the represented balance | `represented_balance` |
| Allow the beneficiary to ignore fee credits | `FeesFit.other`, `FeesAllowed.unchanged` |
| Allow a balance of exactly 2^256 wei | `FeesFit.allowed` |
| Reverse the settlement policy | `settled_adjust` |
| Ignore the value transfer | `balances` |
| Read the entry balance after settlement | `account_call` |
| Reverse the policy or allow arbitrary storage changes between calls | `Installation.account` |
| Replace the constructor's storage with zeros | `Checked.deploy_invariant` |
-/

namespace Omegyu.Compile

open Evm.Gas

variable {c : Contract} {addr : Address} {w : Evm.World}
  {used : Slot.Footprint} {words : List U256} {storage : Loc → U256}
  {oracle : Evm.Gas.Oracle .prague} {replies : Stack.Replies oracle}
  {plan : c.ResourcePlan} {share : Bool} {fuel : Nat} {t : Envelope} {r : Receipt t}
  {I : State → Prop} {adjust : U256 → U256 → Prop} {rely setup : Address → Oracle → Prop}

private theorem represented_balance {R : Sim.Models addr} {s : State}
    (rep : Represents c used R s w) : (w.account addr).balance = s.balance := by
  obtain ⟨m, model, mirror⟩ := rep
  simpa [Ir.Machine.holds, model.balance] using Emit.Mirrors.balance mirror addr

namespace Lifetime

/-- Credits to this account during settlement fit in its balance word.
This is automatic when the account receives neither refunds nor tips. -/
def FeesFit (r : Receipt t) (addr : Address) : Prop :=
  ((Exit.world r.rollback r.answer.result).account addr).balance.toNat +
    Resident.Preserved.credits r addr < 2 ^ 256

theorem FeesFit.other (payer : t.sender ≠ addr) (beneficiary : r.block.coinbase ≠ addr) :
    FeesFit r addr := by
  simp only [FeesFit, Resident.Preserved.credits, payer, beneficiary, ↓reduceIte, Nat.add_zero]
  exact BitVec.isLt _

/-- Check the policy against the refund and tip for this receipt.
The EVM adds those credits modulo the word size. -/
def FeesAllowed (adjust : U256 → U256 → Prop) (r : Receipt t) (addr : Address) : Prop :=
  let before := ((Exit.world r.rollback r.answer.result).account addr).balance
  adjust before (before + BitVec.ofNat 256 (Resident.Preserved.credits r addr))

theorem FeesFit.allowed (room : FeesFit r addr) : FeesAllowed Invariant.donations r addr := by
  unfold FeesFit at room
  have fits : Resident.Preserved.credits r addr < 2 ^ 256 := by omega
  simp only [FeesAllowed, Invariant.donations, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt room]
  exact Nat.le_add_right _ _

theorem FeesAllowed.unchanged (payer : t.sender ≠ addr) (beneficiary : r.block.coinbase ≠ addr) :
    FeesAllowed Eq r addr := by
  simp [FeesAllowed, Resident.Preserved.credits, payer, beneficiary]

private theorem settled_adjust (live : Retained r addr) (room : FeesAllowed adjust r addr)
    (final : r.settled = r.finalize w)
    (same : (w.account addr).balance =
      ((Exit.world r.rollback r.answer.result).account addr).balance) :
    adjust (w.account addr).balance (r.settled.account addr).balance := by
  rw [final, Resident.Preserved.finalized_account, ite_eq_right live]
  unfold FeesAllowed at room
  rw [← same] at room
  exact room

/-- Project the single account view from a full checkpoint. -/
def Position.observes (addr : Address) (words : List U256) (I : State → Prop) (s : Position) : Prop :=
  I (.snapshot s.storage words (s.world.account addr).balance)

/-- The sender is distinct and the incoming payment fits the balance
word. Check settlement credits separately under the chosen policy. -/
structure Call.Within (rely : Address → Oracle → Prop) (adjust : U256 → U256 → Prop)
    (w : Evm.World) (x : Call addr) : Prop where
  trusted : rely addr x.external
  sender : x.tx.sender ≠ addr
  value : (w.account addr).balance.toNat + x.tx.value.toNat < 2 ^ 256
  fees : FeesAllowed adjust x.receipt addr

/-- Other activity preserves the installed code, physical storage and
logical fields. The balance can change according to `adjust`. -/
def accountRules (addr : Address) (rely : Address → Oracle → Prop)
    (adjust : U256 → U256 → Prop := Invariant.donations) : Rules addr Unit where
  allow s x := x.Within rely adjust s.world
  environment s _ t := t.storage = s.storage ∧ Resident.Preserved addr s.world t.world ∧
    adjust (s.world.account addr).balance (t.world.account addr).balance

private theorem balances {x : Call addr} {build : Checked plan replies fuel share}
    (prior : Resident c build.program used addr words storage w)
    (paid : x.Funded build words w) (ok : x.Within rely adjust w) :
    (x.receipt.rollback.account addr).balance = (w.account addr).balance ∧
    (x.receipt.entered.account addr).balance.toNat =
      (w.account addr).balance.toNat + x.tx.value.toNat := by
  obtain ⟨back, moved⟩ := Resident.payment paid.sent paid.billed
  have unchanged : (x.receipt.rollback.account addr).balance = (w.account addr).balance := by
    rw [back]
    exact (Resident.Preserved.reserved x.tx x.block prior.installed).2 ok.sender
  refine ⟨unchanged, ?_⟩
  generalize x.receipt.entered = u at moved ⊢
  simp only [Evm.World.transfer] at moved
  split at moved
  · contradiction
  cases moved
  simp only [Evm.World.account, Std.TreeMap.getD_insert, Std.LawfulEqCmp.compare_eq_iff_eq,
    ↓reduceIte, ok.sender] at unchanged ⊢
  rw [unchanged]
  exact BitVec.toNat_add_of_lt ok.value

variable {build : Checked plan replies fuel share} {x : Call addr}

/-- Use the installed dispatcher's preservation proofs on success. On
revert, the value transfer and the handler's effects both roll back. -/
private theorem account_call (cert : Invariant c I rely setup adjust)
    (paid : x.Funded build words w) (ok : x.Within rely adjust w)
    (agrees : x.Agrees plan build.program used words w storage)
    (live : Retained x.receipt addr) (prior : I (.snapshot storage words (w.account addr).balance)) :
    I (.snapshot (x.next c words storage) words (x.receipt.settled.account addr).balance) := by
  obtain ⟨back, entered⟩ := balances agrees.before paid ok
  have result := agrees.outcome
  unfold Call.next
  cases run : x.source c words storage with
  | error f =>
    rw [run] at result
    obtain ⟨exit, final⟩ := result
    have more := settled_adjust live ok.fees final (by rw [exit]; rfl)
    rw [back] at more
    exact cert.credit _ _ _ _ more prior
  | ok pair =>
    obtain ⟨out, post⟩ := pair
    rw [run] at result
    obtain ⟨after, _, exit, rep, final⟩ := result
    have more := settled_adjust live ok.fees final (by rw [exit]; rfl)
    rw [represented_balance rep] at more
    exact cert.credit _ _ _ _ more (cert.call (ctx := invocation x.tx x.block addr x.external words)
      (s := x.outside.state storage words) ok.trusted entered.symm prior run)

/-- The account certificate is an invariant of the same system used
for whole-world properties. It also covers standalone environment steps. -/
theorem Installation.account (i : Installation build used addr words)
    (cert : Invariant c I rely setup adjust) (initial : i.first.observes addr words I) :
    (i.system (accountRules addr rely adjust)).Invariant
      (Established c build.program used addr words (Position.observes addr words I)) := by
  apply i.invariant _ _ initial
  · intro s call paid ok live agrees before
    exact account_call cert paid.toFunded ok agrees live before
  · intro s _ t step before
    obtain ⟨store, same, money⟩ := step
    constructor
    · rw [store]
      exact before.resident.move same
    · unfold Position.observes
      rw [store]
      exact cert.credit _ _ _ _ money before.holds

end Lifetime

open Lifetime

/-- A successful checked deployment establishes the invariant. It holds
after every surviving settlement in any admissible history of this image.
No source storage or immutable values are supplied by the caller. -/
theorem Checked.deploy_invariant (build : Checked plan replies fuel share)
    (init : build.Creation) (cert : Invariant c I rely setup adjust)
    {b : Evm.Block} {args : ByteArray} {external : Oracle}
    {outside : ∀ u, Outside (t.target w) u}
    (creation : t.to = none) (payload : t.data = build.program.creation ++ args)
    (ordinary : t.target w ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact oracle t b w = .ok r)
    (separates : Hash.Separates keccakWords used c.layout)
    (input : ∀ start, Deployment.Opens t b w r.rollback start →
      init.Input used b w r args external (outside start))
    (trusted : setup (t.target w) external)
    (success : r.success = true) (live : Retained r (t.target w))
    (room : FeesAllowed adjust r (t.target w)) :
    ∃ start s, Deployment.Opens t b w r.rollback start ∧
      c.deploy (invocation t b (t.target w) external) args
        ((outside start).state (fun _ => 0) []) = .ok s ∧
      ∃ i : Lifetime.Installation build used (t.target w) s.immutables,
        i.first = ⟨r.settled, s.storage⟩ ∧
        (i.system (accountRules (t.target w) rely adjust)).Invariant
          (Established c build.program used (t.target w) s.immutables
            (Position.observes (t.target w) s.immutables I)) := by
  obtain ⟨start, s, opened, run, settled, i, first⟩ :=
    build.installation init creation payload ordinary billed separates input success live
  obtain ⟨after, _, exit, rep, _, final⟩ := settled
  have more := settled_adjust live room final (by rw [Evm.World.installCode_account, exit]; rfl)
  rw [Evm.World.installCode_account] at more
  change adjust (after.account (t.target w)).balance _ at more
  rw [represented_balance rep] at more
  refine ⟨start, s, opened, run, i, first, i.account cert ?_⟩
  rw [first]
  exact cert.credit _ _ _ _ more (cert.deploy trusted rfl run)

end Omegyu.Compile
