import Omegyu.Std.ERC.Vault.Law

/-!
# Vault backing across calls

The vault and the asset share one world. A reserve specifies a balance
observation and a condition that protects the vault's funds, independent
of the implementation that supplies them. Excess tokens are allowed.

With passing controls, aliasing the accounts broke `backed_here`.
Ignoring debits or counting an extra asset broke `settle` and
`collect_backed`. Starting from the wrong account broke both issuance
and payout proofs and `donation_backed`. Exchanging the vault and token
stores broke `share_actions`, `conversions` and `backing`.
-/

namespace Omegyu.Std.Vault

open Dsl Settlement

/-- All issued shares belong to holders. The vault has enough underlying
tokens for all accounted assets, and its custody condition holds. -/
structure Accounting (r : Reserve) (vault : Address) (store token : Loc → U256) : Prop where
  shares : Totals (supply { storage := store }).toNat (fun h => (held { storage := store } h).toNat)
  covered : (assets { storage := store }).toNat ≤ r.balance token vault
  guard : r.guard vault token

def Backed (r : Reserve) (vault asset : Address) (stores : Stores) : Prop :=
  Accounting r vault (stores vault) (stores asset)

variable {r : Reserve} {vault token : Address} {s post asked after : Omegyu.State}
  {c : Context} {out : List U256} {a b : U256} {owner receiver : Address}

theorem backed_here (apart : vault ≠ token) :
    Backed r vault token (s.stores vault) ↔ Accounting r vault s.storage (s.others token).storage := by
  rw [Backed, State.stores_self, State.stores_other _ (Ne.symm apart)]

/-- Each payment debits and credits the reserve by exactly the amounts
in the ledger. A payment back to the vault can leave excess backing. -/
private theorem settle (p : Payment) (apart : c.self ≠ p.asset)
    (pays : r.Pays p.asset c.oracle) (prior : Accounting r c.self s.storage (s.others p.asset).storage)
    (total : Totals (supply asked).toNat (fun h => (held asked h).toNat))
    (outside : asked.others = s.others)
    (covered : (assets asked).toNat + p.debit c p.asset c.self ≤
      (assets s).toNat + p.credit p.asset c.self)
    (ran : c.oracle.respond c.toEnv (p.order c) asked = .ok (out, after))
    (yes : received .bool out = .ok true) :
    Accounting r c.self after.storage (after.others p.asset).storage := by
  obtain ⟨store, _, _, moved, kept⟩ := pays p c _ _ out apart rfl ran yes
  have net := moved p.asset c.self
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Reserve.book, ↓reduceIte, outside] at net
  rw [outside] at kept
  rw [store]
  refine ⟨total, ?_, kept prior.guard⟩
  change (assets asked).toNat ≤ _
  have old : (assets s).toNat ≤ r.balance (s.others p.asset).storage c.self := prior.covered
  omega

/-- The asset cannot be the vault or the sender of its own incoming
payment. The balance observation uses the constructor's address. -/
structure Conditions (r : Reserve) (vault token : Address) (c : Context) : Prop where
  host : c.self = vault
  linked : underlying c = token
  apart : c.self ≠ token
  sender : c.self ≠ c.caller
  pays : r.Pays token c.oracle

private theorem collect_backed (cfg : Conditions r vault token c)
    (prior : Accounting r c.self s.storage (s.others token).storage)
    (total : Totals (supply asked).toNat (fun h => (held asked h).toNat))
    (outside : asked.others = s.others)
    (counted : (assets asked).toNat = (assets s).toNat + a.toNat)
    (ran : c.oracle.respond c.toEnv ⟨underlying c, 0, collect c a⟩ asked = .ok (out, after))
    (yes : received .bool out = .ok true) :
    Accounting r c.self after.storage (after.others token).storage := by
  rw [cfg.linked] at ran
  apply settle (s := s) (asked := asked) ⟨.caller, token, c.self, a⟩
    cfg.apart cfg.pays prior total outside _ ran yes
  simp [Payment.debit, Payment.sender, Payment.credit, cfg.sender, counted]

theorem Issued.backed (cfg : Conditions r vault token c)
    (prior : Backed r vault token (s.stores c.self)) (issued : Issued c s post a b receiver) :
    Backed r vault token (post.stores c.self) := by
  obtain ⟨_, _, asked, out, after, credit, minted, counted, _, other, outside, _, _,
    ran, yes, rfl⟩ := issued
  rw [← cfg.host, backed_here cfg.apart] at prior ⊢
  have init : Totals (supply s).toNat (fun h => (held s h).toNat) := prior.shares
  have total : Totals (supply asked).toNat (fun h => (held asked h).toNat) :=
    init.update receiver (by rw [credit, minted]; omega)
      (fun h ne => congrArg BitVec.toNat (other h ne))
  exact collect_backed (s := s) (asked := asked) (after := after) cfg prior total outside counted ran yes

theorem Paid.backed (cfg : Conditions r vault token c)
    (prior : Backed r vault token (s.stores c.self)) (paid : Paid c s post a b receiver owner) :
    Backed r vault token (post.stores c.self) := by
  obtain ⟨asked, out, after, _, debit, burned, counted, other, outside, _, _, ran, yes, rfl⟩ := paid
  rw [← cfg.host, backed_here cfg.apart] at prior
  have total : Totals (supply asked).toNat (fun h => (held asked h).toNat) :=
    (show Totals (supply s).toNat (fun h => (held s h).toNat) from prior.shares).update
      owner (by omega) (fun h ne => congrArg BitVec.toNat (other h ne))
  rw [cfg.linked] at ran
  rw [← cfg.host, backed_here cfg.apart]
  change Accounting r c.self after.storage (after.others token).storage
  apply settle (s := s) (asked := asked) ⟨.contract, token, receiver, a⟩
    cfg.apart cfg.pays prior total outside _ ran yes
  simp only [Payment.debit, Payment.sender, Payment.credit, true_and, ↓reduceIte, counted]
  exact Nat.le_add_right _ _

theorem donation_backed (cfg : Conditions r vault token c)
    (prior : Backed r vault token (s.stores c.self))
    (ok : (IDonation.donate.sig.implement donate).call (a, ()) c s = .ok ((), post)) :
    Backed r vault token (post.stores c.self) := by
  obtain ⟨asked, out, after, counted, _, same, holders, outside, _, ran, yes, rfl⟩ :=
    donate_counts c s post a ok
  rw [← cfg.host, backed_here cfg.apart] at prior ⊢
  have total : Totals (supply asked).toNat (fun h => (held asked h).toNat) := by
    simp only [same, holders]
    exact prior.shares
  exact collect_backed (s := s) (asked := asked) (after := after) cfg prior total outside counted ran yes

/-- A direct transfer, approval or delegated transfer of shares does
not change the reserve and still accounts for every issued share. -/
private theorem share_actions :
    shares.All (Stores.Preserves (Backed r vault token) (Conditions r vault token)) := by
  unfold shares
  rw [Module.all_append]
  constructor
  · intro m installed args ctx before result final cfg prior ok
    have action : ERC20.HolderAction (Root.of State).place.fst ctx.caller before final :=
      ERC20.HolderAction.of_method state.token {} ERC20.Hooks.check_default m installed args ctx
        result (path := [.fst]) rfl ok
    rw [← cfg.host, backed_here cfg.apart] at prior ⊢
    have same : assets final = assets before :=
      action.frame.2 (Root.of State).place.snd
        (by simp [Place.Within, ERC20.balancesAt, Root.place, evm_simp])
        (by simp [Place.Within, ERC20.allowancesAt, Root.place, evm_simp])
    rw [action.frame.1]
    refine ⟨action.balanced prior.shares, ?_, prior.guard⟩
    change (assets final).toNat ≤ _
    rw [same]
    exact prior.covered
  · unfold Module.All
    apply Every.mem
    repeat' first | refine And.intro ?_ ?_ | exact True.intro | apply Stores.Preserves.view; rfl

private theorem conversions :
    (impl virtual).module.All (Stores.Preserves (Backed r vault token) (Conditions r vault token)) := by
  unfold Module.All
  apply Every.mem
  repeat' first | refine And.intro ?_ ?_ | exact True.intro | apply Stores.Preserves.view; rfl
  · rintro ⟨amount, who, _⟩ ctx before result final cfg prior ok
    exact (deposit_mints virtual ctx before final amount result who ok).2.backed cfg prior
  · rintro ⟨amount, who, _⟩ ctx before result final cfg prior ok
    exact (mint_costs virtual ctx before final result amount who ok).2.backed cfg prior
  · rintro ⟨amount, who, fromAccount, _⟩ ctx before result final cfg prior ok
    exact (redeem_pays virtual ctx before final result amount who fromAccount ok).2.backed cfg prior
  · rintro ⟨amount, who, fromAccount, _⟩ ctx before result final cfg prior ok
    exact (withdraw_pays virtual ctx before final amount result who fromAccount ok).2.backed cfg prior

/-- Every installed route preserves backing for any asset implementation
that meets the reserve's payment contract. -/
theorem backing : contract.All (Stores.Preserves (Backed r vault token) (Conditions r vault token)) := by
  have inner : (module virtual).All
      (Stores.Preserves (Backed r vault token) (Conditions r vault token)) := by
    unfold module
    refine Module.all_append.mpr ⟨Module.all_append.mpr ⟨share_actions, conversions⟩, ?_⟩
    unfold Module.All
    apply Every.mem
    refine ⟨?_, trivial⟩
    rintro ⟨amount, _⟩ ctx before ⟨⟩ final cfg prior ok
    exact donation_backed cfg prior ok
  change ((module virtual).around Lock.mutations).All _
  apply Module.all_around
  intro m installed
  exact Lock.preserves_mutations Lock.default rfl (inner m installed)

end Omegyu.Std.Vault
