import Omegyu.Std.ERC.ERC20.Law
import Omegyu.Std.Finance.Covers

/-!
# Conservation and custody for an embedded ERC-20 ledger

The same laws apply to a standalone token and to shares inside a vault.
A holder that has never approved anyone cannot be debited by a different
caller. This also covers delegated transfers of zero and self transfers.

With passing controls, starting from a different store broke the mint,
burn and holder balance laws. Changing the observed owner or spender
broke both frame projections. Debiting the caller instead of the owner
broke `Transfer.net`. Allowing the owner to spend broke both protection
laws. Substituting the host for the caller, clearing other accounts and
zeroing supply broke `of_method`, `frame` and `fixed`.
-/

namespace Omegyu.Std.ERC20

open Omegyu.Dsl

abbrev Ledger := Place (Shape.of State)

def Balanced (p : Ledger) (s : Omegyu.State) : Prop :=
  Totals (supply s p).toNat (fun a => (balance s p a).toNat)

def Unapproved (p : Ledger) (owner : Address) (s : Omegyu.State) : Prop :=
  ∀ spender, allowance s p owner spender = 0

variable {p : Ledger} {s mid post : Omegyu.State} {caller owner to : Address} {n : U256}

theorem Minted.balanced (mint : Minted s post p to n) (prior : Balanced p s) : Balanced p post :=
  prior.update to (by rw [mint.credited, mint.supplied]; omega)
    (fun a h => congrArg BitVec.toNat (mint.others a h))

theorem Burned.balanced (burn : Burned s post p owner n) (prior : Balanced p s) : Balanced p post :=
  prior.update owner (by have := burn.supplied; have := burn.debited; omega)
    (fun a h => congrArg BitVec.toNat (burn.others a h))

/-- A direct or delegated transfer. Keep the authorization evidence
alongside the balance change. -/
structure Transfer (p : Ledger) (caller owner to : Address) (n : U256)
    (s post : Omegyu.State) : Prop where
  effect : ∃ mid, (owner = caller ∧ mid = s ∨ Spent s mid p owner caller n) ∧
    Moved mid post p owner to n

theorem Spent.balance_eq (h : Spent s mid p owner caller n) (a : Address) :
    balance mid p a = balance s p a :=
  h.frame _ fun inside => Place.not_within_fst_snd (Place.within_get (balancesAt p) a) inside

theorem Moved.allowance_eq (h : Moved mid post p owner to n) (a b : Address) :
    allowance post p a b = allowance mid p a b :=
  h.frame _ fun inside => Place.not_within_fst_snd inside
    (((allowancesAt p).get a |>.within_get b).trans ((allowancesAt p).within_get a))

/-- The debit and credit are equal in natural numbers at every holder.
If both addresses coincide, both sides include the same payment. -/
theorem Transfer.net (h : Transfer p caller owner to n s post) :
    n.toNat ≤ (balance s p owner).toNat ∧
    ∀ a, (balance post p a).toNat + (if a = owner then n.toNat else 0) =
      (balance s p a).toNat + (if a = to then n.toNat else 0) := by
  obtain ⟨mid, auth, moved⟩ := h.effect
  have same (a : Address) : balance mid p a = balance s p a :=
    auth.elim (fun eq => eq.2 ▸ rfl) (fun spent => spent.balance_eq a)
  refine ⟨by rw [← same]; exact moved.enough, fun a => ?_⟩
  rw [← same]
  by_cases src : a = owner
  · subst a
    by_cases dst : owner = to
    · simp [dst, show balance post p to = balance mid p to from dst ▸ moved.self dst]
    · simpa [dst] using moved.debited dst
  · by_cases dst : a = to
    · subst a
      simpa [src] using moved.credited (Ne.symm src)
    · simp [src, dst, moved.others a src dst]

/-- For a holder without approvals, only a direct call by that holder
can reduce its balance. Neither payment method grants an approval. -/
theorem Transfer.protects (h : Transfer p caller owner to n s post) {a : Address}
    (safe : Unapproved p a s) :
    Unapproved p a post ∧ (a ≠ caller → (balance s p a).toNat ≤ (balance post p a).toNat) := by
  obtain ⟨mid, auth, moved⟩ := h.effect
  have kept : Unapproved p a mid ∧ (a ≠ caller → a = owner → n.toNat = 0) := by
    rcases auth with ⟨rfl, rfl⟩ | spent
    · exact ⟨safe, fun ne eq => absurd eq ne⟩
    by_cases same : a = owner
    · subst a
      have paid := spent.limited (by rw [safe]; decide)
      rw [safe] at paid
      have zero := Nat.eq_zero_of_add_eq_zero_right paid
      refine ⟨fun b => ?_, fun _ _ => Nat.eq_zero_of_add_eq_zero_left paid⟩
      by_cases eq : b = caller
      · subst b
        exact BitVec.eq_of_toNat_eq zero
      · rw [spent.others _ _ (.inr eq), safe]
    · exact ⟨fun b => (spent.others _ b (.inl same)).trans (safe b), fun _ eq => absurd eq same⟩
  refine ⟨fun b => (moved.allowance_eq a b).trans (kept.1 b), fun ne => ?_⟩
  have net := h.net.2 a
  have zero : (if a = owner then n.toNat else 0) = 0 := by
    split
    · exact kept.2 ne ‹_›
    · rfl
  rw [zero] at net
  omega

/-- The complete set of effects available to holders of a fixed-supply
token. Administrators and supply-changing operations need separate laws. -/
inductive HolderAction (p : Ledger) (caller : Address) (s post : Omegyu.State) : Prop where
  | same (h : post = s)
  | approve {b n} (approval : Approved s post p caller b n)
  | transfer {a b n} (paid : Transfer p caller a b n s post)

namespace HolderAction

variable {ι : Operand}

/-- Identify the exact effect from the installed handler, including
a transfer through an allowance. -/
theorem of_method (t : StoreOf State) (hooks : Hooks) (checked : hooks.Check)
    (m : Method ι) (installed : m ∈ (impl t hooks).module.methods) (args : Values m.params)
    (c : Context) (v : m.result.denote) {path : List Step}
    (ht : (t (V := Ty.denote)).path.eval c = .ok path)
    (ok : m.call args c s = .ok (v, post)) :
    HolderAction ((t (V := Ty.denote)).toPlace path) c.caller s post := by
  by_cases view : m.mutability = .view
  · exact .same (m.view_state view ok)
  change m ∈ [IERC20.totalSupply.sig.implement t.totalSupply.load,
    IERC20.balanceOf.sig.implement (fun a => t.balances[a].load),
    IERC20.allowance.sig.implement (fun a b => t.allowances[a][b].load),
    IERC20.transfer.sig.implement (ERC20.transfer hooks t), IERC20.approve.sig.implement (ERC20.approve t),
    IERC20.transferFrom.sig.implement (transferFrom hooks t)] at installed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at installed
  rcases installed with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl view
  · obtain ⟨to, n, _⟩ := args
    exact .transfer ⟨s, .inl ⟨rfl, rfl⟩, (transfer_ok t checked ht ok).2⟩
  · obtain ⟨to, n, _⟩ := args
    exact .approve (approve_ok t ht ok).2
  · obtain ⟨owner, to, n, _⟩ := args
    obtain ⟨_, mid, spent, moved⟩ := transferFrom_ok t checked ht ok
    exact .transfer ⟨mid, .inr spent, moved⟩

theorem frame (h : HolderAction p caller s post) :
    post.others = s.others ∧ ∀ {τ : Ty} (q : Place (.value τ)),
      ¬q.Within (balancesAt p) → ¬q.Within (allowancesAt p) → post.get q = s.get q := by
  cases h with
  | same eq => subst post; exact ⟨rfl, fun _ _ _ => rfl⟩
  | approve a => exact ⟨a.external, fun q _ other => a.frame q other⟩
  | transfer t =>
    obtain ⟨mid, auth, moved⟩ := t.effect
    rcases auth with ⟨_, rfl⟩ | spent
    · exact ⟨moved.external, fun q other _ => moved.frame q other⟩
    · exact ⟨moved.external.trans spent.external, fun q b a =>
        (moved.frame q b).trans (spent.frame q a)⟩

theorem fixed (h : HolderAction p caller s post) : supply post p = supply s p :=
  h.frame.2 p.fst
    (fun bad => Place.not_within_fst_snd (Place.Within.refl _) (bad.trans (Place.within_fst _)))
    (fun bad => Place.not_within_fst_snd (Place.Within.refl _) (bad.trans (Place.within_snd _)))

theorem balanced (h : HolderAction p caller s post) (prior : Balanced p s) : Balanced p post := by
  unfold Balanced
  rw [h.fixed]
  cases h with
  | same eq => subst post; exact prior
  | approve a =>
    have same (b : Address) : balance post p b = balance s p b :=
      a.frame _ fun inside => Place.not_within_fst_snd (Place.within_get (balancesAt p) b) inside
    simp only [same]
    exact prior
  | @transfer src dest n t =>
    have net := t.net.2
    apply prior.move src dest
    · intro eq
      have := net src
      simp only [eq, ↓reduceIte] at this
      simp only [eq]
      omega
    · intro ne
      have left := net src
      have right := net dest
      simp only [ne, Ne.symm ne, ↓reduceIte] at left right
      omega
    · intro a ha hb
      simpa [ha, hb] using net a

theorem protects (h : HolderAction p caller s post) {a : Address} (other : a ≠ caller)
    (safe : Unapproved p a s) :
    Unapproved p a post ∧ (balance s p a).toNat ≤ (balance post p a).toNat := by
  cases h with
  | same eq => subst post; exact ⟨safe, Nat.le_refl _⟩
  | approve approval =>
    refine ⟨fun b => (approval.others a b (.inl other)).trans (safe b), ?_⟩
    have eq : balance post p a = balance s p a := approval.frame _ fun inside =>
      Place.not_within_fst_snd (Place.within_get (balancesAt p) a) inside
    rw [eq]
    exact Nat.le_refl _
  | transfer t => exact ⟨(t.protects safe).1, (t.protects safe).2 other⟩

end HolderAction
end Omegyu.Std.ERC20
