import Omegyu.Compile.Law.Inventory
import Omegyu.Logic.Handler
import Omegyu.Std.ERC.Token
import Omegyu.Std.ERC.ERC20.Conservation
import Omegyu.Std.Security.Restricted.Law
import Omegyu.Logic.Policy

/-!
# A fixed supply for every choice of ERC-20 metadata

The storage model distinguishes mapping keys. Compilation additionally
requires hash separation for the keys used. No token route uses an oracle.

Mutations checked with passing controls

* Issuing to self broke `issued`. Omitting metadata broke `routes`.
  Reading the caller's balance for a different holder broke `queries`.
* Requiring a strictly larger balance broke `transfer_succeeds` and
  `delegated_succeeds`. Requiring a strictly larger allowance broke
  `delegated_succeeds`. Inverting the spender check broke `approve_succeeds`.
* Overwriting the recipient balance broke `move_ok`, including its
  self-transfer postcondition. See the ERC20 law index for changes to
  the guards, debit, credit and approval used in the remaining proofs.
* Substituting the token for the caller broke `module_action`. Clearing
  other accounts broke `module_ledger_only`.
* Inserting an external transfer into a ledger operation broke the
  ERC20 postconditions used by `ledger_only` and `supply_constant`.
-/

namespace Omegyu.Std.Token

open Dsl

variable {ι : Operand}

def ledger : Place (Shape.of ERC20.State) := (Root.of ERC20.State).place

def balance (s : State) (holder : Address) : U256 := ERC20.balance s ledger holder
def supply (s : State) : U256 := ERC20.supply s ledger
def allowance (s : State) (owner spender : Address) : U256 := ERC20.allowance s ledger owner spender

/-- The fixed supply token exposes exactly ERC-20 with metadata.
Lowering emits the corresponding selectors and no receiver. -/
theorem routes (info : ERC20.Metadata) :
    Compile.Dispatch (fixed info) IERC20Metadata.schema.methods :=
  { methods := rfl, receive := rfl }

/-- Creation issues exactly the requested amount to the deployer. -/
theorem issued (info : ERC20.Metadata) (c : Context) (s post : State) (amount : U256)
    (ok : (Fn.apply (fixed info).ctor (amount, ())).run c s = .ok ((), post)) :
    ERC20.Minted s post ledger c.caller amount := by
  change (ERC20.mint state (.env .caller) (.var amount) .unit fun _ => .ret (.const ())).run
    c s = .ok ((), post) at ok
  obtain ⟨_, minted, done⟩ := ERC20.mint_ok rfl rfl rfl ok
  cases done
  exact minted

/-- All three queries observe the same ledger, without changing it. -/
theorem queries (info : ERC20.Metadata) (c : Context) (s : State) (a b : Address) :
    ((fixed info).handler IERC20.totalSupply.sig).run c s = .ok (supply s, s) ∧
    ((fixed info).handler IERC20.balanceOf.sig).run a c s = .ok (balance s a, s) ∧
    ((fixed info).handler IERC20.allowance.sig).run a b c s = .ok (allowance s a b, s) :=
  ⟨rfl, rfl, rfl⟩

/-- A funded transfer between valid addresses succeeds, including a full
withdrawal or a self-transfer. A bound on the recipient is necessary
because this law also covers arbitrary initial storage. -/
theorem transfer_succeeds (c : Context) (s : State) (to : Address) (amount : U256)
    (sender : c.caller ≠ 0) (recipient : to ≠ 0) (funded : amount ≤ balance s c.caller)
    (room : to ≠ c.caller → (balance s to).toNat + amount.toNat < 2 ^ 256) :
    ∃ post, (IERC20.transfer.sig.implement (ι := ι) (ERC20.transfer {} state)).call
      (to, amount, ()) c s = .ok (true, post) := by
  simp only [ERC20.transfer, ERC20.move, balance, ERC20.balance, ERC20.balancesAt,
    ledger, state, evm_simp] at funded room ⊢
  by_cases same : to = c.caller
  · subst to
    simp [evm_simp, funded]
    refine ⟨sender, _, _, ⟨funded, rfl⟩, _, ⟨?_, rfl⟩, rfl⟩
    bv_omega
  · specialize room same
    simp [evm_simp, funded, same, room]
    exact ⟨sender, recipient, _, _, ⟨funded, rfl⟩, rfl⟩

theorem approve_succeeds (c : Context) (s : State) (spender : Address) (amount : U256)
    (owner : c.caller ≠ 0) (valid : spender ≠ 0) :
    ∃ post, (IERC20.approve.sig.implement (ι := ι) (ERC20.approve state)).call
      (spender, amount, ()) c s = .ok (true, post) := by
  simp [ERC20.approve, state, evm_simp]
  exact ⟨owner, valid⟩

theorem delegated_succeeds (c : Context) (s : State) (owner to : Address) (amount : U256)
    (sender : owner ≠ 0) (recipient : to ≠ 0) (funded : amount ≤ balance s owner)
    (approved : amount ≤ allowance s owner c.caller)
    (room : to ≠ owner → (balance s to).toNat + amount.toNat < 2 ^ 256) :
    ∃ post, (IERC20.transferFrom.sig.implement (ι := ι) (ERC20.transferFrom {} state)).call
      (owner, to, amount, ()) c s = .ok (true, post) := by
  by_cases inf : allowance s owner c.caller = BitVec.allOnes 256
  all_goals
    simp only [ERC20.transferFrom, ERC20.move, ERC20.spend, ERC20.unlimited, allowance,
      ERC20.allowance, ERC20.allowancesAt, balance, ERC20.balance, ERC20.balancesAt,
      ledger, state, evm_simp] at approved funded room inf ⊢
    simp [evm_simp]
  · refine ⟨_, _, .inr ⟨inf, rfl⟩, sender, recipient, funded, _, ⟨funded, rfl⟩, _, ⟨?_, rfl⟩, rfl⟩
    by_cases same : to = owner
    · subst to
      simp [evm_simp]
      bv_omega
    · simpa [evm_simp, same] using room same
  · refine ⟨_, _, .inl ⟨inf, approved, _, ⟨approved, rfl⟩, rfl⟩, sender, recipient, ?_, _,
      ⟨?_, rfl⟩, _, ⟨?_, rfl⟩, rfl⟩
    · simpa [evm_simp] using funded
    · simp [evm_simp]
      exact funded
    · by_cases same : to = owner
      · subst to
        simp [evm_simp]
        bv_omega
      · simpa [evm_simp, same] using room same

theorem transfer_rejects (c : Context) (s : State) (to : Address) (amount : U256)
    (sender : c.caller ≠ 0) (recipient : to ≠ 0) (short : balance s c.caller < amount) :
    (IERC20.transfer.sig.implement (ι := ι) (ERC20.transfer {} state)).call (to, amount, ()) c s =
      .error (.error ERC20.Error.ERC20InsufficientBalance.decl [c.caller.toWord,
        balance s c.caller, amount]) := by
  have insufficient : ¬ amount ≤ balance s c.caller := by bv_omega
  simp only [ERC20.transfer, ERC20.move, balance, ERC20.balance, ERC20.balancesAt, ledger,
    state, evm_simp] at insufficient ⊢
  simp [insufficient]
  split
  · exact absurd ‹_› sender
  split
  · exact absurd ‹_› recipient
  rfl

theorem transfer_moves (c : Context) (s post : State) (to : Address) (amount : U256)
    (result : Bool)
    (ok : (IERC20.transfer.sig.implement (ι := ι) (ERC20.transfer {} state)).call (to, amount, ())
      c s = .ok (result, post)) :
    result = true ∧ ERC20.Moved s post ledger c.caller to amount :=
  ERC20.transfer_ok state ERC20.Hooks.check_default rfl ok

theorem transfer_self (c : Context) (s post : State) (amount : U256) (result : Bool)
    (ok : (IERC20.transfer.sig.implement (ι := ι) (ERC20.transfer {} state)).call
      (c.caller, amount, ()) c s = .ok (result, post)) (holder : Address) :
    balance post holder = balance s holder := by
  have moved := (transfer_moves c s post _ _ _ ok).2
  by_cases same : holder = c.caller
  · subst holder
    exact moved.self rfl
  · exact moved.others holder same same

theorem approved (c : Context) (s post : State) (spender : Address) (amount : U256)
    (result : Bool)
    (ok : (IERC20.approve.sig.implement (ι := ι) (ERC20.approve state)).call (spender, amount, ())
      c s = .ok (result, post)) :
    result = true ∧ ERC20.Approved s post ledger c.caller spender amount :=
  ERC20.approve_ok state rfl ok

/-- On success the requested transfer occurred. Exactly one allowance
is consumed, with the unlimited sentinel left unchanged. -/
theorem delegated (c : Context) (s post : State) (owner to : Address) (amount : U256)
    (result : Bool)
    (ok : (IERC20.transferFrom.sig.implement (ι := ι) (ERC20.transferFrom {} state)).call
      (owner, to, amount, ()) c s = .ok (result, post)) :
    result = true ∧ amount.toNat ≤ (balance s owner).toNat ∧
    (owner ≠ to → (balance post owner).toNat + amount.toNat = (balance s owner).toNat ∧
      (balance post to).toNat = (balance s to).toNat + amount.toNat) ∧
    (owner = to → balance post owner = balance s owner) ∧
    (∀ a, a ≠ owner → a ≠ to → balance post a = balance s a) ∧
    post.logs = ⟨ERC20.Event.Transfer.decl, (owner, to, amount, ())⟩ :: s.logs ∧
    (if allowance s owner c.caller = BitVec.allOnes 256 then
        allowance post owner c.caller = BitVec.allOnes 256
      else (allowance post owner c.caller).toNat + amount.toNat =
        (allowance s owner c.caller).toNat) ∧
    ∀ a b, a ≠ owner ∨ b ≠ c.caller → allowance post a b = allowance s a b := by
  obtain ⟨yes, mid, spent, moved⟩ := ERC20.transferFrom_ok state ERC20.Hooks.check_default rfl ok
  change ERC20.Spent s mid ledger owner c.caller amount at spent
  change ERC20.Moved mid post ledger owner to amount at moved
  have unchanged (a : Address) : ERC20.balance mid ledger a = ERC20.balance s ledger a :=
    spent.frame _ (by simp [Place.Within, ERC20.allowancesAt, ERC20.balancesAt, ledger, evm_simp])
  have kept (a b : Address) : allowance post a b = allowance mid a b :=
    moved.frame _ (by simp [Place.Within, ERC20.allowancesAt, ERC20.balancesAt, ledger, evm_simp])
  refine ⟨yes, ?_, ?_, fun eq => (moved.self eq).trans (unchanged _),
    fun a ha hb => (moved.others a ha hb).trans (unchanged a), ?_, ?_,
    fun a b ne => (kept a b).trans (spent.others _ _ ne)⟩
  · unfold balance
    rw [← unchanged]
    exact moved.enough
  · intro ne
    unfold balance
    rw [← unchanged owner, ← unchanged to]
    exact ⟨moved.debited ne, moved.credited ne⟩
  · rw [moved.logged, spent.silent]
  · rw [kept]
    split
    · rename_i inf
      rw [spent.unlimited inf]
      exact inf
    · exact spent.limited (by assumption)

/-- Every installed method is a read or one of the three standard
holder operations. No administrative entry can bypass the ledger. -/
theorem module_action (info : ERC20.Metadata) (m : Method ι)
    (installed : m ∈ (ERC20.module (ι := ι) state { metadata := some info }).methods)
    (args : Values m.params) (c : Context) (s post : State) (result : m.result.denote)
    (ok : m.call args c s = .ok (result, post)) :
    ERC20.HolderAction ledger c.caller s post := by
  change m ∈ (ERC20.impl state {}).module.methods ++ (ERC20.metadata info).module.methods at installed
  rcases List.mem_append.mp installed with core | extra
  · exact ERC20.HolderAction.of_method state {} ERC20.Hooks.check_default m core args c result
      (path := []) rfl ok
  · apply ERC20.HolderAction.same
    apply m.view_state _ ok
    change m ∈ [IERC20Metadata.name.sig.implement (pure (text info.name)),
      IERC20Metadata.symbol.sig.implement (pure (text info.symbol)),
      IERC20Metadata.decimals.sig.implement (pure (.const info.decimals))] at extra
    simp only [List.mem_cons, List.not_mem_nil, or_false] at extra
    rcases extra with rfl | rfl | rfl <;> rfl

/-- A holder action of the token's methods, in a contract that installs
any value, changes at most balances and allowances. -/
theorem module_ledger_only (info : ERC20.Metadata) (m : Method ι)
    (installed : m ∈ (ERC20.module (ι := ι) state { metadata := some info }).methods)
    (args : Values m.params) (c : Context) (s post : State) (result : m.result.denote)
    (ok : m.call args c s = .ok (result, post)) :
    post.others = s.others ∧ ∀ {τ : Ty} (p : Place (.value τ)),
      ¬p.Within (ERC20.balancesAt ledger) → ¬p.Within (ERC20.allowancesAt ledger) →
      post.get p = s.get p :=
  (module_action info m installed args c s post result ok).frame

/-- A holder action changes at most balances and allowances. This also
applies to an embedded token with these operations and the same root. -/
theorem ledger_only (info : ERC20.Metadata) (m : Method (fixed info).immutables)
    (installed : m ∈ (fixed info).methods)
    (args : Values m.params) (c : Context) (s post : State) (result : m.result.denote)
    (ok : m.call args c s = .ok (result, post)) :
    post.others = s.others ∧ ∀ {τ : Ty} (p : Place (.value τ)),
      ¬p.Within (ERC20.balancesAt ledger) → ¬p.Within (ERC20.allowancesAt ledger) →
      post.get p = s.get p :=
  module_ledger_only info m installed args c s post result ok

/-- No route of the token's methods, in a contract that installs any
value, can alter issuance. -/
theorem module_supply_constant (info : ERC20.Metadata) (m : Method ι)
    (installed : m ∈ (ERC20.module (ι := ι) state { metadata := some info }).methods)
    (args : Values m.params) (c : Context) (s post : State) (result : m.result.denote)
    (ok : m.call args c s = .ok (result, post)) : supply post = supply s :=
  (module_ledger_only info m installed args c s post result ok).2 ledger.fst
    (by simp [Place.Within, ledger, ERC20.balancesAt, evm_simp])
    (by simp [Place.Within, ledger, ERC20.allowancesAt, evm_simp])

/-- No route, including delegated transfers, can alter issuance. -/
theorem supply_constant (info : ERC20.Metadata) (m : Method (fixed info).immutables)
    (installed : m ∈ (fixed info).methods)
    (args : Values m.params) (c : Context) (s post : State) (result : m.result.denote)
    (ok : m.call args c s = .ok (result, post)) : supply post = supply s :=
  module_supply_constant info m installed args c s post result ok

end Omegyu.Std.Token
