import Omegyu.Logic.Invariant
import Omegyu.Logic.Index
import Omegyu.Compile.Resources.Provider
import Omegyu.Logic.Interface
import Omegyu.Std.ERC.Token.Law
import Omegyu.Std.Finance.Settlement.Law

/-!
# The installed token provides exact payments

A typed payment runs the installed token handler. Token balances, supply
and allowances come from that account's ledger. No oracle response or
accounting property of the caller is assumed.

With passing controls, starting from nonzero storage broke `initial`.
Allowing a transaction by the protected owner broke `independent`.
Changing the recipient broke `payment`. Reporting zero balances broke
`payments`.
-/

namespace Omegyu.Std.Token

open Compile Dsl Settlement

/-- The issuance is fully accounted for and nobody can spend the
custodian's funds through an allowance. -/
structure Custody (owner : Address) (issued : U256) (s : State) : Prop where
  fixed : supply s = issued
  total : ERC20.Balanced ledger s
  safe : ERC20.Unapproved ledger owner s

def reserve (issued : U256) : Reserve where
  balance store who := (balance { storage := store } who).toNat
  guard owner store := Custody owner issued { storage := store }

variable {s post : State} {asset : Address} {c : Context} {p : Payment} {out : List U256}
  {w : World} {depth : Nat} {info : ERC20.Metadata}

/-- Successful creation distributes exactly the decoded issuance.
No holder has granted an allowance. -/
theorem initial {data : ByteArray} (fresh : s.storage = fun _ => 0)
    (ok : (fixed info).deploy c data s = .ok post) :
    ∃ amount : U256, Values.read [.u256] data 0 = some (amount, ()) ∧
      ∀ owner, Custody owner amount post := by
  obtain ⟨⟨amount, _⟩, v, after, read, ran, rfl⟩ := Contract.deploy_entry ok
  have mint := issued info _ s after amount (Stmt.indexed_ok _ ran)
  have zero : supply s = 0 := by
    change supply { storage := s.storage } = _
    rw [fresh]; rfl
  have prior : ERC20.Balanced ledger s := by
    change Totals (supply s).toNat _
    rw [zero]
    apply Totals.empty
    intro a
    change (balance { storage := s.storage } a).toNat = _
    rw [fresh]; rfl
  refine ⟨amount, read, fun owner => ⟨?_, mint.balanced prior, ?_⟩⟩
  · apply BitVec.eq_of_toNat_eq
    change (ERC20.supply after ledger).toNat = _
    rw [mint.supplied, show ERC20.supply s ledger = 0 from zero]
    exact Nat.zero_add _
  · intro spender
    have sub := (((ERC20.allowancesAt ledger).get owner).within_get spender).trans
      ((ERC20.allowancesAt ledger).within_get owner)
    have same : allowance after owner spender = allowance s owner spender :=
      mint.frame _ (fun bad => Place.not_within_fst_snd bad sub)
        (fun bad => Place.not_within_fst_snd bad (sub.trans (Place.within_snd _)))
    apply same.trans
    change allowance { storage := s.storage } owner spender = 0
    rw [fresh]; rfl

/-- An independent transaction may send tokens to a protected holder.
It cannot spend that holder's funds or affect another account's storage. -/
theorem independent {owner : Address} {amount : U256}
    (m : Method (fixed info).immutables) (mem : m ∈ (fixed info).entries)
    {args : Values m.params} {v : m.result.denote} (other : owner ≠ c.caller)
    (prior : Custody owner amount { storage := s.storage })
    (ok : m.call args c s = .ok (v, post)) :
    Custody owner amount { storage := post.storage } ∧
    (balance s owner).toNat ≤ (balance post owner).toNat ∧ post.others = s.others := by
  have action := module_action info m mem args c s post v ok
  have heldSafe := action.protects other prior.safe
  exact ⟨⟨action.fixed.trans prior.fixed, action.balanced prior.total, heldSafe.1⟩,
    heldSafe.2, action.frame.1⟩

/-- Recover the exact transfer from either typed payment method. -/
theorem payment (known : w.code asset = some (fixed info).respond)
    (target : p.asset = asset)
    (ok : (w.oracle depth).respond c.toEnv (p.order c) s = .ok (out, post)) :
    ∃ after, ERC20.Transfer ledger c.self (p.sender c) p.recipient p.amount
      (s.enter c.self asset) after ∧ post = after.enter asset c.self := by
  subst asset
  obtain ⟨src, a, who, amount⟩ := p
  cases src with
  | contract =>
    let m := IERC20.transfer.sig.implement (ι := .unit) (ERC20.transfer {} state)
    obtain ⟨_, _, after, _, ran, _, back⟩ :=
      World.called (C := fixed info) known m rfl (who, amount, ()) rfl
        (by change 32 * 2 < 2 ^ 256; decide) (value := 0) (env := c.toEnv) ok
    have moved := (ERC20.transfer_ok (ι := .unit) state ERC20.Hooks.check_default
      (path := []) rfl ran).2
    exact ⟨after, ⟨_, .inl ⟨rfl, rfl⟩, moved⟩, back⟩
  | caller =>
    let m := IERC20.transferFrom.sig.implement (ι := .unit) (ERC20.transferFrom {} state)
    obtain ⟨_, _, after, _, ran, _, back⟩ :=
      World.called (C := fixed info) known m rfl (c.caller, who, amount, ()) rfl
        (by change 32 * 3 < 2 ^ 256; decide) (value := 0) (env := c.toEnv) ok
    obtain ⟨_, mid, spent, moved⟩ := ERC20.transferFrom_ok (ι := .unit) state
      ERC20.Hooks.check_default (path := []) rfl ran
    exact ⟨after, ⟨mid, .inr spent, moved⟩, back⟩

theorem payments (known : w.code asset = some (fixed info).respond) :
    w.Provides (fun o => ∀ issued, (reserve issued).Pays asset o) := by
  intro depth issued p c s post out apart eq ok _
  obtain ⟨after, moved, rfl⟩ := payment known eq ok
  have action := ERC20.HolderAction.transfer moved
  have back : after.account asset c.self = s.toAccount := by
    simp only [State.account, apart, ↓reduceIte, action.frame.1]
    exact State.account_self s c.self
  have front : (s.enter c.self asset).toAccount = s.others asset := by
    simp [State.enter, State.account, Ne.symm apart]
  have finish : (after.enter asset c.self).others asset = after.toAccount :=
    State.account_self after asset
  refine ⟨congrArg Account.storage back, congrArg Account.transient back, ?_, ?_, ?_⟩
  · rw [Reserve.book, ite_eq_left rfl, ← front]
    exact moved.net.1
  · intro token who
    by_cases here : token = asset
    · subst token
      simp only [Reserve.book, ↓reduceIte, finish, ← front, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, Payment.debit, Payment.credit, eq, true_and]
      exact moved.net.2 who
    · simp [Reserve.book, here, Payment.debit, Payment.credit, eq]
  · rw [finish, ← front]
    intro prior
    have supplySame : supply after = supply (s.enter c.self asset) := action.fixed
    exact ⟨supplySame.trans prior.fixed, action.balanced prior.total, (moved.protects prior.safe).1⟩

/-- Bind the runtime and its payment guarantee once, at a symbolic address. -/
def provider (asset : Address) {caps calls fuel share}
    (t : Certified (fixed info) caps calls fuel share) : Provider calls where
  address := asset
  endpoint := t.endpoint ()
  promise := fun o => ∀ issued, (reserve issued).Pays asset o
  prove _ known _ := payments (info := info) known

end Omegyu.Std.Token
