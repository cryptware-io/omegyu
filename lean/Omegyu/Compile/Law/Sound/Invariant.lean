import Omegyu.Compile.Law.Sound.History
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
| Allow the beneficiary to ignore fee credits | `FeesFit.other` |
| Allow a balance of exactly 2^256 wei | `settled_balance` |
| Allow a one-wei loss between calls | `Established.credit`, `Established.history` |
| Ignore the value transfer | `balances` |
| Read the entry balance after settlement | `Established.next` |
| Require a strictly positive credit between calls | `Call.Admissible.direct` |
| Return the initial storage after the last call | `Maintained.finish` |
| Replace the constructor's storage with zeros | `Checked.deploy_invariant` |
-/

namespace Omegyu.Compile

open Evm.Gas

variable {c : Contract} {p : Compiled} {addr : Address} {w : Evm.World}
  {used : Slot.Footprint} {words : List U256} {storage : Loc → U256}
  {oracle : Evm.Gas.Oracle .prague} {replies : Stack.Replies oracle}
  {plan : c.ResourcePlan} {share : Bool} {fuel : Nat} {t : Envelope} {r : Receipt t}
  {I : State → Prop} {rely setup : Address → Oracle → Prop}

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

private theorem settled_balance (live : Retained r addr) (room : FeesFit r addr)
    (final : r.settled = r.finalize w)
    (same : (w.account addr).balance =
      ((Exit.world r.rollback r.answer.result).account addr).balance) :
    (w.account addr).balance.toNat ≤ (r.settled.account addr).balance.toNat := by
  unfold FeesFit at room
  rw [← same] at room
  rw [final, Resident.Preserved.finalized_account, ite_eq_right live]
  have fits : Resident.Preserved.credits r addr < 2 ^ 256 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt room]
  exact Nat.le_add_right _ _

/-- At a checkpoint the installation survives and the property holds
with the actual ether balance of the settled account. -/
structure Established (c : Contract) (p : Compiled) (used : Slot.Footprint) (I : State → Prop)
    (addr : Address) (words : List U256) (storage : Loc → U256) (w : Evm.World) : Prop where
  resident : Resident c p used addr words storage w
  holds : I (.snapshot storage words (w.account addr).balance)

/-- Other activity can credit ether between transactions. The evidence
concerns the account's code, physical storage and balance only. -/
theorem Established.credit (held : Established c p used I addr words storage w)
    (cert : Invariant c I rely setup) {next : Evm.World}
    (same : Resident.Preserved addr w next)
    (paid : (w.account addr).balance.toNat ≤ (next.account addr).balance.toNat) :
    Established c p used I addr words storage next :=
  ⟨held.resident.move same, cert.credit _ _ _ _ paid held.holds⟩

/-- Extra conditions for reasoning about ether in the transaction model.
Require a distinct transaction sender. Each incoming payment must fit
in the account's balance word. -/
structure Call.Within (rely : Address → Oracle → Prop) (w : Evm.World) (x : Call addr) : Prop where
  trusted : rely addr x.external
  sender : x.tx.sender ≠ addr
  value : (w.account addr).balance.toNat + x.tx.value.toNat < 2 ^ 256
  fees : FeesFit x.receipt addr

private theorem balances {x : Call addr} {build : Checked plan replies fuel share}
    (prior : Resident c build.program used addr words storage w)
    (paid : x.Funded build words w) (ok : x.Within rely w) :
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
theorem Established.next (held : Established c build.program used I addr words storage w)
    (cert : Invariant c I rely setup) (paid : x.Funded build words w)
    (ok : x.Within rely w) (agrees : x.Agrees plan build.program used words w storage)
    (live : Retained x.receipt addr) :
    Established c build.program used I addr words (x.next c words storage) x.receipt.settled := by
  refine ⟨agrees.checkpoint.1 live, ?_⟩
  obtain ⟨back, entered⟩ := balances held.resident paid ok
  have result := agrees.outcome
  unfold Call.next
  cases run : x.source c words storage with
  | error f =>
    rw [run] at result
    obtain ⟨exit, final⟩ := result
    have more := settled_balance live ok.fees final (by rw [exit]; rfl)
    rw [back] at more
    exact cert.credit _ _ _ _ more held.holds
  | ok pair =>
    obtain ⟨out, post⟩ := pair
    rw [run] at result
    obtain ⟨after, _, exit, rep, final⟩ := result
    have more := settled_balance live ok.fees final (by rw [exit]; rfl)
    rw [represented_balance rep] at more
    exact cert.credit _ _ _ _ more (cert.call (ctx := invocation x.tx x.block addr x.external words)
      (s := x.outside.state storage words) ok.trusted entered.symm held.holds run)

/-- Admit a funded call after any intervening effects that preserve the
installed code and storage and can only increase the ether balance. -/
def Call.Allowed (build : Checked plan replies fuel share) (used : Slot.Footprint)
    (words : List U256) (rely : Address → Oracle → Prop) (w : Evm.World)
    (storage : Loc → U256) (x : Call addr) : Prop :=
  ∃ start, Resident.Preserved addr w start ∧
    (w.account addr).balance.toNat ≤ (start.account addr).balance.toNat ∧
    x.Admissible build used words start storage ∧ x.Within rely start

theorem Call.Admissible.direct (paid : x.Admissible build used words w storage)
    (ok : x.Within rely w) : x.Allowed build used words rely w storage :=
  ⟨w, ⟨rfl, rfl⟩, Nat.le_refl _, paid, ok⟩

/-- Check every surviving settlement. Deleting the account ends this
installation, even if the same address later receives new code. -/
def Maintained (c : Contract) (p : Compiled) (used : Slot.Footprint) (I : State → Prop)
    (addr : Address) (words : List U256) (storage : Loc → U256) (w : Evm.World)
    (xs : List (Call addr)) : Prop :=
  Throughout c words (fun _ st x => Retained x.receipt addr →
    Established c p used I addr words (x.next c words st) x.receipt.settled) w storage xs

/-- Every finite prefix preserves the property. Admission supplies the
resource and external call evidence, with no invariant premise per call. -/
theorem Established.history (held : Established c build.program used I addr words storage w)
    (cert : Invariant c I rely setup)
    (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (separates : Hash.Separates keccakWords used c.layout)
    (xs : List (Call addr))
    (allowed : Throughout c words (Call.Allowed build used words rely) w storage xs) :
    Maintained c build.program used I addr words storage w xs := by
  induction xs generalizing w storage with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨⟨start, same, more, paid, ok⟩, tail⟩ := allowed
    have before := held.credit cert same more
    have agrees := Call.sound before.resident ordinary separates paid
    have after := before.next cert paid.toFunded ok agrees
    exact ⟨after, fun live => ih (after live) (tail live)⟩

/-- Read the property and physical representation after the last call. -/
theorem Maintained.finish {xs : List (Call addr)}
    (history : Maintained c p used I addr words storage w xs)
    (initial : Established c p used I addr words storage w)
    (live : ∀ x ∈ xs, Retained x.receipt addr) :
    Established c p used I addr words (xs.foldl (fun s x => x.next c words s) storage)
      (xs.foldl (fun _ x => x.receipt.settled) w) := by
  induction xs generalizing w storage with
  | nil => exact initial
  | cons x xs ih =>
    have kept := live x List.mem_cons_self
    exact ih (history.2 kept) (history.1 kept) (fun y h => live y (List.mem_cons_of_mem _ h))

end Lifetime

open Lifetime

/-- A successful checked deployment establishes the invariant. It holds
after every surviving settlement in any admissible history of this image.
No source storage or immutable values are supplied by the caller. -/
theorem Checked.deploy_invariant (build : Checked plan replies fuel share)
    (init : build.Creation) (cert : Invariant c I rely setup)
    {b : Evm.Block} {args : ByteArray} {external : Oracle}
    {outside : ∀ u, Outside (t.target w) u}
    (creation : t.to = none) (payload : t.data = build.program.creation ++ args)
    (ordinary : t.target w ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact oracle t b w = .ok r)
    (separates : Hash.Separates keccakWords used c.layout)
    (input : ∀ start, Deployment.Opens t b w r.rollback start →
      init.Input used b w r args external (outside start))
    (trusted : setup (t.target w) external)
    (success : r.success = true) (live : Retained r (t.target w)) (room : FeesFit r (t.target w)) :
    ∃ start s, Deployment.Opens t b w r.rollback start ∧
      c.deploy (invocation t b (t.target w) external) args
        ((outside start).state (fun _ => 0) []) = .ok s ∧
      Established c build.program used I (t.target w) s.immutables s.storage r.settled ∧
      ∀ xs : List (Call (t.target w)), Throughout c s.immutables
        (Call.Allowed build used s.immutables rely) r.settled s.storage xs →
        Maintained c build.program used I (t.target w) s.immutables s.storage r.settled xs := by
  rcases build.deploy_calls_sound init creation payload ordinary billed separates input with
    refused | ⟨start, opened, _, _, settled, follows⟩
  · rw [refused.failed] at success
    contradiction
  cases run : c.deploy (invocation t b (t.target w) external) args
      ((outside start).state (fun _ => 0) []) with
  | error f =>
    rw [run] at follows
    rw [show r.success = false from follows] at success
    contradiction
  | ok s =>
    rw [run] at follows settled
    obtain ⟨after, _, exit, rep, _, final⟩ := settled
    have more := settled_balance live room final (by rw [Evm.World.installCode_account, exit]; rfl)
    rw [Evm.World.installCode_account] at more
    change (after.account (t.target w)).balance.toNat ≤ _ at more
    rw [represented_balance rep] at more
    have initial := cert.deploy trusted rfl run
    have first : Established c build.program used I (t.target w) s.immutables s.storage r.settled :=
      ⟨follows.1.1 live, cert.credit _ _ _ _ more initial⟩
    exact ⟨start, s, opened, run, first, first.history cert ordinary separates⟩

end Omegyu.Compile
