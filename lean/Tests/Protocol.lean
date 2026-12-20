import Omegyu.Std.ERC.Vault.Law.Protocol

/-!
# Use registered contracts from a third account

An acknowledgment alone doesn't prove payment. Check exact custody
after calls from a client and across a history of vault and token calls.

With passing controls, a zero payment broke the witness in `unfunded`.
Using the reserve before the call broke `nested`. Requiring an arbitrary
group to hold all shares broke `shareholders`.
-/

namespace Tests.Protocol

open Omegyu Omegyu.Std Omegyu.Compile Omegyu.Compile.Network

private def falseReceipt : Oracle where
  respond _ _ s := .ok ([1], s)

/-- An oracle that acknowledges an unfunded transfer doesn't satisfy
the obligation a registered token discharges. -/
theorem unfunded : ¬ (Token.reserve 0).Pays 2 falseReceipt := by
  intro pays
  have h := pays ⟨.contract, 2, 3, 1⟩ { self := 4, caller := 1, origin := 1 } {} {} [1]
    (by decide) rfl rfl rfl
  exact absurd h.2.2.1 (by change ¬ (1 ≤ (0 : Nat)); decide)

-- Checking only an upper bound would miss a missing unit of issuance.
example : ¬ Totals 1 (fun _ : Bool => 0) := by
  rintro ⟨_, xs, _, total⟩
  have zero (ys : List Bool) : (ys.map fun _ => 0 : List Nat).sum = 0 := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  exact Nat.zero_ne_one ((zero xs).symm.trans total)

variable {asset vault : Address} {limits : List MethodLimit} (p : Vault.Pricing asset limits)
    {issued : U256} {foreign : World} {net : Network .prague}

/-- A caller can use both registered implementations without a payment
hypothesis. The same statement works for any forwarded gas cap. -/
theorem nested (apart : vault ≠ asset) (pool : (p.provider apart).Registered net)
    (token : p.payments.provider.Registered net)
    (env : Dispatch) (other : env.self ≠ vault) {depth : Nat} {s post : State}
    (configured : (s.account env.self vault).immutables = p.pool.words)
    (prior : Vault.Backed (Token.reserve issued) vault asset (s.stores env.self))
    {req : Request} {out : List U256}
    (ran : ((net.source foreign).oracle depth).respond env ⟨vault, 0, req⟩ s = .ok (out, post)) :
    (Vault.assets { storage := post.stores env.self vault }).toNat ≤
      (Token.balance { storage := post.stores env.self asset } vault).toNat :=
  (p.protects (foreign := foreign) apart pool token depth issued env 0 req s post out
    other configured prior ran).covered

/-- Pick any group of holders after any admitted history. Their shares
fit the outstanding supply and every unit of that supply has an owner. -/
theorem shareholders {used : Domain} {domain : Invocation.Continuation .prague}
    {first last : Position} {xs : List (Network.Event (p.network vault))}
    (apart : vault ≠ asset) (closed : (p.network vault).Closed used domain)
    (installed : (p.network vault).RepresentsAll used first.stores first.world)
    (initial : Vault.Backed (Token.reserve issued) vault asset first.stores)
    (run : ((p.network vault).system used domain foreign (·.caller ≠ vault)
      first).Run first xs last)
    (holders : List Address) (unique : holders.Nodup) :
    let s : State := { storage := last.stores vault }
    let shares := fun who => (Vault.held s who).toNat
    (holders.map shares).sum ≤ (Vault.supply s).toNat ∧
      ∃ all : List Address, all.Nodup ∧ (all.map shares).sum = (Vault.supply s).toNat := by
  have totals := (p.history apart closed installed initial run).2.1.shares
  exact ⟨totals.covers _ unique, totals.attained⟩

end Tests.Protocol
