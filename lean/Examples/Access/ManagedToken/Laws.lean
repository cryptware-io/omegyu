import Omegyu.Logic.Handler
import Examples.Access.ManagedToken
import Omegyu.Std.ERC.ERC20.Law
import Omegyu.Std.Security.Ownable.Law
import Omegyu.Std.Security.Pausable.Law

/-!
# Managed token

The administrator receives the initial issue. Only the owner can mint
or pause transfers. A nominee gains those powers only on acceptance.
Mapping isolation on chain requires Keccak separation.

Mutation checks with passing controls:
* Removing the pause hook broke `transfer_paused` and `transfer_moves`.
* Allowing anyone to mint broke `mint_unauthorized` and `mint_mints`.
* Changing pause authority and adding a burn route broke `routes`.
* Skipping the pause check or issuing to the deployer broke `created`.
* On 2026-12-19, taking the owner from the caller in place of the
  administrator broke `created`.
-/

namespace Examples.ManagedToken

open Omegyu Omegyu.Dsl Omegyu.Std

def tokenAt : Place (Shape.of ERC20.State) := (Root.of ERC20.State).place

theorem token_eq (s : Omegyu.State) :
    s.root ERC20.State = s.as ERC20.State tokenAt := rfl

theorem owner_get (s : Omegyu.State) :
    (s.root Ownable.State).owner = s.get (Root.of Ownable.State).place.fst := rfl

theorem pending_get (s : Omegyu.State) :
    (s.root Ownable.State).pendingOwner = s.get (Root.of Ownable.State).place.snd := rfl

/-- The methods the contract installs, each named by its signature and the
code that implements it. -/
theorem routes :
    contract.entries
      = [ IERC20.totalSupply.sig.implement ERC20.state.totalSupply.load,
          IERC20.balanceOf.sig.implement fun holder => ERC20.state.balances[holder].load,
          IERC20.allowance.sig.implement fun holder spender =>
            ERC20.state.allowances[holder][spender].load,
          IERC20.transfer.sig.implement (ERC20.transfer hooks ERC20.state),
          IERC20.approve.sig.implement (ERC20.approve ERC20.state),
          IERC20.transferFrom.sig.implement (ERC20.transferFrom hooks ERC20.state),
          IERC20Metadata.name.sig.implement (pure "Managed Token"),
          IERC20Metadata.symbol.sig.implement (pure "MGT"),
          IERC20Metadata.decimals.sig.implement (pure (.const 18)),
          IMint.mint.sig.implement (ERC20.mintTo ERC20.state (.owner Ownable.state)),
          IOwnable.owner.sig.implement Ownable.state.owner.load,
          IOwnable.pendingOwner.sig.implement Ownable.state.pendingOwner.load,
          IOwnable.transferOwnership.sig.implement (Ownable.transferOwnership Ownable.state),
          IOwnable.acceptOwnership.sig.implement (Ownable.acceptOwnership Ownable.state),
          IOwnable.renounceOwnership.sig.implement (Ownable.renounceOwnership Ownable.state),
          IPausable.paused.sig.implement Pausable.state.load,
          IPausable.pause.sig.implement
            (Pausable.pause Pausable.state (Ownable.onlyOwner Ownable.state)),
          IPausable.unpause.sig.implement
            (Pausable.unpause Pausable.state (Ownable.onlyOwner Ownable.state)) ] :=
  rfl

/-- On creation the configured administrator receives the entire issue,
including when someone else submits the deployment transaction. -/
theorem created (admin : Address) (amount : U256) (c : Context) (s post : Omegyu.State)
    (fresh : (s.root Ownable.State).pendingOwner = 0)
    (empty : (s.root ERC20.State).totalSupply = 0)
    (unfunded : (s.root ERC20.State).balances admin = 0)
    (ok : (Fn.apply contract.ctor (admin, amount, ())).indexed.run c s = .ok ((), post)) :
    admin ≠ 0 ∧ (post.root Ownable.State).owner = admin ∧
    (post.root Ownable.State).pendingOwner = 0 ∧
    (post.root ERC20.State).totalSupply = amount ∧
    (post.root ERC20.State).balances admin = amount ∧
    post.get Pausable.flag.place = false := by
  simp only [token_eq, ← ERC20.supply_eq_view, ← ERC20.balance_eq_view, pending_get,
    owner_get, ERC20.supply, ERC20.balance, ERC20.balancesAt, tokenAt, evm_simp] at fresh empty unfunded ⊢
  change (Fn.apply (token.setup (κ := .unit)) (admin, amount, ())).indexed.run c s =
    .ok ((), post) at ok
  simp [token, ERC20.issued, Ownable.twoStep, Pausable.controlled, Pausable.whenNotPaused,
    Ownable.init, ERC20.mint, evm_simp, empty, unfunded, BitVec.isLt] at ok
  obtain ⟨_, ⟨valid, rfl⟩, ⟨_, rfl⟩, running⟩ := ok
  simp_all [evm_simp]

/-- The token's hook only checks. -/
private theorem hooks_check : hooks.Check :=
  fun _ _ _ => Pausable.whenNotPaused_isCheck _

/-- While the contract is paused, a transfer fails with `EnforcedPause`. -/
theorem transfer_paused (c : Context) (s : Omegyu.State) (to : Address) (amount : U256)
    (stopped : s.get Pausable.flag.place = true) :
    (contract.handler IERC20.transfer.sig).run to amount c s
      = .error (.error Pausable.Error.EnforcedPause.decl []) := by
  change (IERC20.transfer.sig.implement (ERC20.transfer hooks ERC20.state)).call
    (to, amount, ()) c s = _
  simp only [Root.place, evm_simp] at stopped
  simp only [ERC20.transfer, ERC20.move, hooks, Pausable.whenNotPaused, evm_simp]
  simp [stopped]
  rfl

/-- A transfer that succeeds moved exactly the amount from the caller to the
recipient, while the contract was not paused. -/
theorem transfer_moves (c : Context) (s s' : Omegyu.State) (to : Address) (amount : U256)
    (result : Bool)
    (ok : (contract.handler IERC20.transfer.sig).run to amount c s = .ok (result, s')) :
    ERC20.Moved s s' tokenAt c.caller to amount ∧ s.get Pausable.flag.place = false := by
  change (IERC20.transfer.sig.implement (ERC20.transfer hooks ERC20.state)).call
    (to, amount, ()) c s = .ok (result, s') at ok
  have ok := Method.call_ok ok
  simp only [ERC20.transfer, evm_simp] at ok
  refine ⟨?_, ?_⟩
  · obtain ⟨_, moved, rest⟩ := ERC20.move_ok hooks_check rfl rfl rfl rfl ok
    simp [evm_simp] at rest
    exact rest.2 ▸ moved
  · cases stopped : s.get Pausable.flag.place
    · rfl
    · simp only [Root.place, evm_simp] at stopped
      simp only [ERC20.move, hooks, evm_simp] at ok
      simp [stopped] at ok

attribute [-evm_simp] Ownable.state

/-- A mint by anyone but the owner fails with `OwnableUnauthorizedAccount`. -/
theorem mint_unauthorized (c : Context) (s : Omegyu.State) (to : Address) (amount : U256)
    (stranger : c.caller ≠ (s.root Ownable.State).owner) :
    (contract.handler IMint.mint.sig).run to amount c s
      = .error (.error Ownable.Error.OwnableUnauthorizedAccount.decl
          (Ty.address.encode c.caller)) := by
  change (IMint.mint.sig.implement (ERC20.mintTo ERC20.state (.owner Ownable.state))).call
    (to, amount, ()) c s = _
  simp only [owner_get, Root.place, evm_simp] at stranger
  simp only [ERC20.mintTo, Authority.authorize, Authority.owner, Ownable.onlyOwner, Ownable.requireAccount, evm_simp]
  simp only [Ownable.state, evm_simp]
  simp [stranger, bind, Except.bind]
  rfl

/-- A mint that succeeds was the owner's and created exactly the amount for
the recipient. -/
theorem mint_mints (c : Context) (s s' : Omegyu.State) (to : Address) (amount : U256)
    (ok : (contract.handler IMint.mint.sig).run to amount c s = .ok ((), s')) :
    Ownable.entitled c.caller (s.root Ownable.State).owner ∧ ERC20.Minted s s' tokenAt to amount := by
  obtain ⟨allowed, _, minted⟩ :=
    ERC20.mintTo_ok ERC20.state (.owner Ownable.state) c s s' to amount rfl ok
  obtain ⟨path, hp, owner⟩ := (Authority.owner_allows Ownable.state c s).mp allowed
  cases hp
  exact ⟨owner, minted⟩

/-- Every installed route obeys the handoff rules. The nominee gains no
mint or pause power. Renunciation is absorbing because neither role can
authorize the next change. -/
theorem administration (m : Method contract.immutables) (installed : m ∈ contract.entries)
    (args : Values m.params) (c : Context) (s post : Omegyu.State) (result : m.result.denote)
    (ok : m.call args c s = .ok (result, post)) :
    let a := (s.root Ownable.State)
    let b := (post.root Ownable.State)
    ((post.root ERC20.State).totalSupply = (s.root ERC20.State).totalSupply ∨
      m = IMint.mint.sig.implement (ERC20.mintTo ERC20.state (.owner Ownable.state))) ∧
    ((post.root ERC20.State).totalSupply = (s.root ERC20.State).totalSupply ∧
      post.get Pausable.flag.place = s.get Pausable.flag.place ∨ Ownable.entitled c.caller a.owner) ∧
    ((b.owner = a.owner ∧ b.pendingOwner = a.pendingOwner) ∨
      (Ownable.entitled c.caller a.owner ∧
        (b.owner = a.owner ∨ (b.owner = 0 ∧ b.pendingOwner = 0))) ∨
      (Ownable.entitled c.caller a.pendingOwner ∧ b.owner = c.caller ∧ b.pendingOwner = 0)) := by
  dsimp only
  by_cases view : m.mutability = .view
  · rw [m.view_state view ok]
    exact ⟨.inl rfl, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  simp only [owner_get, pending_get, token_eq, ← ERC20.supply_eq_view]
  rw [routes] at installed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at installed
  rcases installed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl view
  · obtain ⟨to, amount, _⟩ := args
    have moved := (transfer_moves c s post to amount _ ok).1
    refine ⟨.inl ?_, .inl ⟨?_, ?_⟩, .inl ⟨?_, ?_⟩⟩
    all_goals exact moved.frame _ (by simp [Place.Within, ERC20.balancesAt, tokenAt, evm_simp])
  · obtain ⟨spender, amount, _⟩ := args
    have approved := (ERC20.approve_ok ERC20.state rfl ok).2
    refine ⟨.inl ?_, .inl ⟨?_, ?_⟩, .inl ⟨?_, ?_⟩⟩
    all_goals exact approved.frame _ (by simp [Place.Within, ERC20.allowancesAt, tokenAt, evm_simp])
  · obtain ⟨sender, to, amount, _⟩ := args
    obtain ⟨_, mid, spent, moved⟩ := ERC20.transferFrom_ok ERC20.state hooks_check rfl ok
    refine ⟨.inl ?_, .inl ⟨?_, ?_⟩, .inl ⟨?_, ?_⟩⟩
    all_goals
      exact (moved.frame _ (by simp [Place.Within, ERC20.balancesAt, tokenAt, evm_simp])).trans
        (spent.frame _ (by simp [Place.Within, ERC20.allowancesAt, tokenAt, evm_simp]))
  · obtain ⟨to, amount, _⟩ := args
    obtain ⟨authorized, minted⟩ := mint_mints c s post to amount ok
    refine ⟨.inr rfl, .inr authorized, .inl ⟨?_, ?_⟩⟩
    all_goals apply minted.frame <;> simp [Place.Within, ERC20.balancesAt, tokenAt, evm_simp]
  · obtain ⟨next, _⟩ := args
    obtain ⟨auth, done⟩ := (Ownable.nominated Ownable.state c s rfl trivial next).of_ok ok
    refine ⟨.inl ?_, .inl ⟨?_, ?_⟩, .inr (.inl ⟨auth, .inl done.current⟩)⟩
    all_goals exact done.frame _ (by simp [Place.Within, Ownable.state, tokenAt, evm_simp])
  · obtain ⟨auth, done⟩ := (Ownable.accepted Ownable.state c s rfl trivial).of_ok ok
    refine ⟨.inl ?_, .inl ⟨?_, ?_⟩, .inr (.inr ⟨auth, done.current, done.nominee⟩)⟩
    all_goals exact done.frame _ (by simp [Place.Within, Ownable.state, tokenAt, evm_simp])
  · obtain ⟨auth, done⟩ := (Ownable.renounced Ownable.state c s rfl trivial).of_ok ok
    refine ⟨.inl ?_, .inl ⟨?_, ?_⟩, .inr (.inl ⟨auth, .inr ⟨done.current, done.nominee⟩⟩)⟩
    all_goals exact done.frame _ (by simp [Place.Within, Ownable.state, tokenAt, evm_simp])
  all_goals
    have ok := Method.call_ok ok
    simp only [Pausable.pause, Pausable.unpause, evm_simp] at ok
    simp [Ownable.state, evm_simp] at ok
    obtain ⟨auth, done⟩ := ok
    cases hp : s.get Pausable.flag.place <;> simp [evm_simp] at hp <;>
      simp [hp] at done <;> try contradiction
    cases done
    refine ⟨.inl ?_, .inr auth, .inl ⟨?_, ?_⟩⟩
    all_goals simp [ERC20.supply, tokenAt, evm_simp]

end Examples.ManagedToken
