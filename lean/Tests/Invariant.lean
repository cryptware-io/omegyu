import Examples.Assets.Wrapped.Laws
import Omegyu.Compile.Law.Sound.Invariant

/-!
# Solvency from deployment to the last surviving settlement

Use the actual Wrapped certificate and project the sum bound for an
arbitrary group of holders. A composition or receiver that grants a
credit without payment must fail the very same specification.

With a passing control, changing the grant from one wei to zero broke
`unfunded`.
-/

namespace Tests.Invariant

open Omegyu Omegyu.Dsl Omegyu.Compile Omegyu.Compile.Lifetime Examples.Wrapped

/-- Two claims can exceed a reserve that covers each claim individually. -/
example : ¬ Std.Covers 5 (fun _ : Bool => 3) := by
  intro h
  have := h [false, true] (by decide)
  contradiction

structure IGrant where
  grant : Call Unit
  deriving Interface

def gift : IGrant.Impl where
  grant := do state.balances[caller] ≔ 1

def extra : Contract := (impl.module ++ gift.module).deployed "Extended"

def receiver : Contract := impl.module.deployed "Receiver" (receive := Receiver.ofCode gift.grant)

private def context : Context := { self := 2, caller := 1, origin := 1 }
private def issued : Omegyu.State :=
  ({} : Omegyu.State).set ((Root.of Examples.Wrapped.State).place.get (1 : Address)) 1

private theorem unfunded {m : Method .unit} (args : Values m.params) (v : m.result.denote)
    (run : m.call args context {} = .ok (v, issued)) :
    ¬ Invariant.Preserves Solvent Callbacks m := by
  intro law
  have trusted : Callbacks context.self context.oracle := by
    constructor
    · unfold Std.Lock.Frozen; intros; contradiction
    · unfold Std.Lock.NoDebit; intros; contradiction
  have post := law args context {} v issued 0 trusted (.inr rfl) rfl
    (Std.Covers.empty fun _ => rfl) run
  have bad := post [1] (by decide)
  exact Nat.not_succ_le_zero 0 bad

/-- An extra method from another module is part of the inventory. -/
example : ¬ Invariant extra Solvent Callbacks := by
  intro cert
  exact unfunded (m := extra.handler IGrant.grant.sig) () () rfl
    (cert.entries _ (extra.handler_mem IGrant.grant.sig))

/-- Empty calldata reaches a receiver even when the payment is zero. -/
example : ¬ Invariant receiver Solvent Callbacks := by
  intro cert
  exact unfunded (m := receiver.receiver) () () rfl
    (cert.entries _ receiver.receiver_mem)

open Evm.Gas

/-- For any certified Wrapped image and admissible history, the sum of
the chosen holders' claims fits the final account's actual ether balance. -/
example {caps calls fuel share} (release : Certified contract caps calls fuel share)
    {t : Envelope} {b : Evm.Block} {w : Evm.World} {r : Receipt t}
    {external : Omegyu.Oracle} {outside : ∀ u, Outside (t.target w) u}
    {used : Slot.Footprint}
    (creation : t.to = none) (payload : t.data = release.build.program.creation)
    (ordinary : t.target w ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact calls.oracle t b w = .ok r)
    (separates : Hash.Separates keccakWords used contract.layout)
    (input : ∀ start, Deployment.Opens t b w r.rollback start →
      release.creation.Input used b w r .empty external (outside start))
    (success : r.success = true) (live : Retained r (t.target w)) (room : FeesFit r (t.target w)) :
    ∃ words storage, ∀ xs : List (Call (t.target w)),
      Throughout contract words (Call.Allowed release.build used words Callbacks)
        r.settled storage xs →
      (∀ x ∈ xs, Retained x.receipt (t.target w)) →
      let final := xs.foldl (fun _ x => x.receipt.settled) r.settled
      let stored := xs.foldl (fun s x => x.next contract words s) storage
      Resident contract release.build.program used (t.target w) words stored final ∧
      ∀ holders : List Address, holders.Nodup →
        (holders.map fun a => (owed { storage := stored } a).toNat).sum ≤
          (final.account (t.target w)).balance.toNat := by
  obtain ⟨_, s, _, _, first, history⟩ := release.build.deploy_invariant release.creation solvency
    (args := .empty) creation (by simpa using payload) ordinary billed separates input
    trivial success live room
  refine ⟨s.immutables, s.storage, fun xs allowed retained => ?_⟩
  have last := (history xs allowed).finish first retained
  exact ⟨last.resident, last.holds⟩

end Tests.Invariant
