import Omegyu.Logic.Index
import Omegyu.Logic.Check
import Omegyu.Logic.Derive
import Omegyu.Std.ERC.ERC20
import Omegyu.Std.Security.Capability.Law

/-!
# Laws of the token

What moving and minting tokens do to balances and the supply, for any hooks
that only check, wherever the token is kept.  The laws are stated on `move`
and `mint` and `burn`, which account for all balance changes, as a
relation between the state before and the state after; a contract's laws
follow from them without unfolding the token.  The token is at the place
`t.toPlace path` its store `t` names, once the keys on its way are computed.

Balances are compared as natural numbers, so "plus the amount" means it:
the checked arithmetic of the token is what excludes wrapping.

Mutations replayed on 2026-12-14 with a passing control.
Injecting a typed IERC20 transfer to the caller into move, mint, burn,
approval or allowance spending broke the corresponding law in each
of five separate checks. Each of those laws now requires unchanged
external accounts.
Replacing `t.balances[recipient] += amount`
with `t.balances[recipient] ≔ amount` in `move` and in `mint` makes `move_ok`
and `mint_ok` fail, the recipient no longer holding its old balance plus
the amount.

With passing controls, crediting instead of debiting the supply or logging
the wrong address broke `burn_ok`. Logging a different minter broke
`mint_ok`. Removing either guard broke `mintTo_ok` or `burnOwn_ok`.
Burning the contract's balance or changing the zero-recipient check
also broke those laws. Coupling the burn option to the mint option or
omitting metadata broke `routes`.

Inverting either transfer address check broke `move_ok`, the holder
check broke `burn_ok` and either approval check broke `approve_ok`.
Swapping the allowance keys on write broke `approve_ok` and, separately,
`spend_ok`. Crediting the caller broke `transfer_ok` and `transferFrom_ok`.
Reversing who granted the allowance also broke `transferFrom_ok`.
-/

namespace Omegyu.Std.ERC20

variable {ι : Operand}

/-- The place of the balances. -/
def balancesAt (p : Place (Shape.of State)) : Place (Shape.of (Address → U256)) := p.snd.fst

/-- The place of the allowances. -/
def allowancesAt (p : Place (Shape.of State)) : Place (Shape.of (Address → Address → U256)) :=
  p.snd.snd

/-- The balance of a holder in the token at `p`. -/
def balance (s : Omegyu.State) (p : Place (Shape.of State)) (holder : Address) : U256 :=
  s.get ((balancesAt p).get holder)

/-- The supply of the token at `p`. -/
def supply (s : Omegyu.State) (p : Place (Shape.of State)) : U256 := s.get p.fst

/-- What a spender may still move of a holder's tokens. -/
def allowance (s : Omegyu.State) (p : Place (Shape.of State)) (holder spender : Address) :
    U256 :=
  s.get (((allowancesAt p).get holder).get spender)

/-- The balance is the token's balances as the state holds them. -/
theorem balance_eq_view (s : Omegyu.State) (p : Place (Shape.of State)) (holder : Address) :
    balance s p holder = (s.as State p).balances holder := rfl

/-- The supply is the token's supply as the state holds it. -/
theorem supply_eq_view (s : Omegyu.State) (p : Place (Shape.of State)) :
    supply s p = (s.as State p).totalSupply := rfl

/-- The allowance is the token's allowances as the state holds them. -/
theorem allowance_eq_view (s : Omegyu.State) (p : Place (Shape.of State))
    (holder spender : Address) :
    allowance s p holder spender = (s.as State p).allowances holder spender := rfl

/-- Hooks that only check. -/
def Hooks.Check (hooks : Hooks) : Prop :=
  ∀ {ι : Operand} sender recipient amount,
    (hooks.beforeTransfer (ι := ι) (V := Ty.denote) sender recipient amount).IsCheck

/-- The default hooks do nothing, so they only check. -/
theorem Hooks.check_default : ({} : Hooks).Check :=
  fun _ _ _ => Code.IsCheck.pure

/-- What a move of `amount` from `sender` to `recipient` did to the token
at `p`. -/
structure Moved (s s' : Omegyu.State) (p : Place (Shape.of State)) (sender recipient : Address)
    (amount : U256) : Prop where
  valid : sender ≠ 0 ∧ recipient ≠ 0
  /-- The sender held the amount. -/
  enough : amount.toNat ≤ (balance s p sender).toNat
  /-- The sender holds the amount less. -/
  debited : sender ≠ recipient →
    (balance s' p sender).toNat + amount.toNat = (balance s p sender).toNat
  /-- The recipient holds the amount more. -/
  credited : sender ≠ recipient →
    (balance s' p recipient).toNat = (balance s p recipient).toNat + amount.toNat
  /-- A move to oneself changes no balance. -/
  self : sender = recipient → balance s' p sender = balance s p sender
  /-- No other balance changed. -/
  others : ∀ holder, holder ≠ sender → holder ≠ recipient →
    balance s' p holder = balance s p holder
  /-- Nothing outside the balances changed. -/
  frame : ∀ {τ : Ty} (q : Place (.value τ)), ¬q.Within (balancesAt p) → s'.get q = s.get q
  external : s'.others = s.others
  /-- One `Transfer` was emitted. -/
  logged : s'.logs
    = ⟨Event.Transfer.decl, (sender, recipient, amount, ())⟩
      :: s.logs

/-- When a move and what follows it succeed, the tokens moved in the token
at `t` and what follows ran from the state after the move. -/
theorem move_ok {hooks : Hooks} (check : hooks.Check) {t : Store Ty.denote State}
    {sender recipient : Expr Ty.denote .address} {amount : Expr Ty.denote .u256}
    {a b : Address} {x : U256} {c : Context} {s : Omegyu.State} {path : List Step}
    (ht : t.path.eval c = .ok path)
    (hs : sender.eval c = .ok a) (hr : recipient.eval c = .ok b) (hx : amount.eval c = .ok x)
    {ρ : Ty} {k : Unit → Stmt Ty.denote ι ρ} {r : ρ.denote × Omegyu.State}
    (ok : (move hooks t sender recipient amount ρ k).run c s = .ok r) :
    ∃ s', Moved s s' (t.toPlace path) a b x ∧ (k ()).run c s' = .ok r := by
  simp only [move] at ok
  replace ok := (check sender recipient amount).of_ok ok
  simp only [evm_simp, ht, hs, hr, hx] at ok
  simp [evm_simp] at ok
  obtain ⟨src, dst, _, _, ⟨enough, rfl⟩, _, ⟨fits, rfl⟩, ok⟩ := ok
  refine ⟨_, ?_, ok⟩
  constructor
  · exact ⟨src, dst⟩
  · simpa [balance, balancesAt, Ref.toPlace, evm_simp] using enough
  · intro distinct
    simp [balance, balancesAt, Ref.toPlace, evm_simp, distinct, Ne.symm distinct] at enough ⊢
    bv_omega
  · intro distinct
    simp [balance, balancesAt, Ref.toPlace, evm_simp, Ne.symm distinct] at fits ⊢
    bv_omega
  · rintro rfl
    simp [balance, balancesAt, Ref.toPlace, evm_simp]
    exact BitVec.sub_add_cancel _ _
  · intro holder notSender notRecipient
    simp [balance, balancesAt, Ref.toPlace, evm_simp, notSender, notRecipient]
  · intro τ q other
    have toSender := Place.ne_of_not_within other [.key (Ty.address.encode a)]
    have toRecipient := Place.ne_of_not_within other [.key (Ty.address.encode b)]
    simp only [balancesAt, Ref.toPlace, evm_simp] at toSender toRecipient ⊢
    simp [evm_simp, State.read_write_of_ne, toSender, toRecipient]
  · cases h : t.region <;> rfl
  · simp [evm_simp]

/-- What minting `amount` to `recipient` did to the token at `p`. -/
structure Minted (s s' : Omegyu.State) (p : Place (Shape.of State)) (recipient : Address)
    (amount : U256) : Prop where
  valid : recipient ≠ 0
  /-- The supply grew by the amount. -/
  supplied : (supply s' p).toNat = (supply s p).toNat + amount.toNat
  /-- The recipient holds the amount more. -/
  credited : (balance s' p recipient).toNat = (balance s p recipient).toNat + amount.toNat
  /-- No other balance changed. -/
  others : ∀ holder, holder ≠ recipient → balance s' p holder = balance s p holder
  /-- Nothing outside the balances and the supply changed. -/
  frame : ∀ {τ : Ty} (q : Place (.value τ)), ¬q.Within (balancesAt p) → ¬q.Within p.fst →
    s'.get q = s.get q

  external : s'.others = s.others
  logged : s'.logs = ⟨Event.Transfer.decl, (0, recipient, amount, ())⟩ :: s.logs

/-- When a mint and what follows it succeed, the tokens were created in the
token at `t` and what follows ran from the state after the mint. -/
theorem mint_ok {t : Store Ty.denote State} {recipient : Expr Ty.denote .address}
    {amount : Expr Ty.denote .u256} {b : Address} {x : U256} {c : Context} {s : Omegyu.State}
    {path : List Step} (ht : t.path.eval c = .ok path)
    (hr : recipient.eval c = .ok b) (hx : amount.eval c = .ok x)
    {ρ : Ty} {k : Unit → Stmt Ty.denote ι ρ} {r : ρ.denote × Omegyu.State}
    (ok : (mint t recipient amount ρ k).run c s = .ok r) :
    ∃ s', Minted s s' (t.toPlace path) b x ∧ (k ()).run c s' = .ok r := by
  simp only [mint, evm_simp, ht, hr, hx] at ok
  simp [evm_simp] at ok
  obtain ⟨valid, _, ⟨grows, rfl⟩, _, ⟨fits, rfl⟩, ok⟩ := ok
  refine ⟨_, ?_, ok⟩
  constructor
  · exact valid
  · simp [supply, Ref.toPlace, evm_simp, State.read_write_of_ne] at grows ⊢
    bv_omega
  · simp [balance, balancesAt, Ref.toPlace, evm_simp] at fits ⊢
    bv_omega
  · intro holder notRecipient
    simp [balance, balancesAt, Ref.toPlace, evm_simp, State.read_write_of_ne, notRecipient]
  · intro τ q notBalances notSupply
    have toRecipient := Place.ne_of_not_within notBalances [.key (Ty.address.encode b)]
    have toSupply := Place.ne_of_not_within notSupply []
    simp only [balancesAt, Ref.toPlace, evm_simp] at toRecipient toSupply ⊢
    simp [evm_simp, State.read_write_of_ne, toRecipient, toSupply]
  · cases h : t.region <;> rfl
  · cases h : t.region <;> rfl

/-- What spending `amount` of what `spender` may move of `holder`'s tokens
did to the token at `p`. -/
structure Spent (s s' : Omegyu.State) (p : Place (Shape.of State)) (holder spender : Address)
    (amount : U256) : Prop where
  /-- A limited allowance covered the amount and is the amount less. -/
  limited : allowance s p holder spender ≠ BitVec.allOnes 256 →
    (allowance s' p holder spender).toNat + amount.toNat = (allowance s p holder spender).toNat
  /-- An unlimited allowance stays unlimited. -/
  unlimited : allowance s p holder spender = BitVec.allOnes 256 → s' = s
  /-- Every other owner and spender pair keeps its allowance. -/
  others : ∀ a b, a ≠ holder ∨ b ≠ spender → allowance s' p a b = allowance s p a b
  /-- Nothing outside the allowances changed. -/
  frame : ∀ {τ : Ty} (q : Place (.value τ)), ¬q.Within (allowancesAt p) → s'.get q = s.get q
  external : s'.others = s.others
  /-- Nothing was emitted. -/
  silent : s'.logs = s.logs

/-- When spending an allowance of the token at `t` and what follows it
succeed, the allowance covered the amount and what follows ran from the
state after. -/
theorem spend_ok {t : Store Ty.denote State} {holder spender : Expr Ty.denote .address}
    {amount : Expr Ty.denote .u256} {h sp : Address} {x : U256} {c : Context} {s : Omegyu.State}
    {path : List Step} (ht : t.path.eval c = .ok path)
    (hh : holder.eval c = .ok h) (hs : spender.eval c = .ok sp) (hx : amount.eval c = .ok x)
    {ρ : Ty} {k : Unit → Stmt Ty.denote ι ρ} {r : ρ.denote × Omegyu.State}
    (ok : (spend t holder spender amount ρ k).run c s = .ok r) :
    ∃ s', Spent s s' (t.toPlace path) h sp x ∧ (k ()).run c s' = .ok r := by
  simp only [spend, ERC20.unlimited, evm_simp, ht, hh, hs, hx] at ok
  simp [evm_simp] at ok
  obtain ⟨s', (⟨limited, _, _, ⟨enough, rfl⟩, rfl⟩ | ⟨unlimited, rfl⟩), ok⟩ := ok
  · refine ⟨_, ?_, ok⟩
    constructor
    · intro _
      simp [allowance, allowancesAt, Ref.toPlace, evm_simp] at enough ⊢
      bv_omega
    · intro unlimited
      simp [allowance, allowancesAt, Ref.toPlace, evm_simp] at unlimited
      exact absurd unlimited limited
    · intro a b different
      rcases different with ha | hb
      · simp [allowance, allowancesAt, Ref.toPlace, evm_simp, ha]
      · simp [allowance, allowancesAt, Ref.toPlace, evm_simp, hb]
    · intro τ q other
      have toAllowance := Place.ne_of_not_within other
        [.key (Ty.address.encode h), .key (Ty.address.encode sp)]
      simp only [allowancesAt, Ref.toPlace, evm_simp] at toAllowance ⊢
      simp [evm_simp, State.read_write_of_ne, toAllowance]
    · cases h : t.region <;> rfl
    · simp [evm_simp]
  · refine ⟨_, ?_, ok⟩
    constructor
    · intro limited
      simp [allowance, allowancesAt, Ref.toPlace, evm_simp] at limited
      exact absurd unlimited limited
    · intro _
      rfl
    · intro _ _ _
      rfl
    · intro τ q _
      rfl
    · rfl
    · rfl

/-- A burn reduces just the source balance and the supply. -/
structure Burned (s s' : Omegyu.State) (p : Place (Shape.of State)) (holder : Address)
    (amount : U256) : Prop where
  valid : holder ≠ 0
  supplied : (supply s' p).toNat + amount.toNat = (supply s p).toNat
  debited : (balance s' p holder).toNat + amount.toNat = (balance s p holder).toNat
  others : ∀ a, a ≠ holder → balance s' p a = balance s p a
  frame : ∀ {τ : Ty} (q : Place (.value τ)), ¬q.Within (balancesAt p) → ¬q.Within p.fst →
    s'.get q = s.get q
  external : s'.others = s.others
  logged : s'.logs = ⟨Event.Transfer.decl, (holder, 0, amount, ())⟩ :: s.logs

theorem burn_ok {t : Store Ty.denote State} {holder : Expr Ty.denote .address}
    {amount : Expr Ty.denote .u256} {b : Address} {x : U256} {c : Context} {s : Omegyu.State}
    {path : List Step} (ht : t.path.eval c = .ok path)
    (hr : holder.eval c = .ok b) (hx : amount.eval c = .ok x)
    {ρ : Ty} {k : Unit → Stmt Ty.denote ι ρ} {r : ρ.denote × Omegyu.State}
    (ok : (burn t holder amount ρ k).run c s = .ok r) :
    ∃ s', Burned s s' (t.toPlace path) b x ∧ (k ()).run c s' = .ok r := by
  simp only [burn, evm_simp, ht, hr, hx] at ok
  simp [evm_simp] at ok
  obtain ⟨valid, _, _, ⟨enough, rfl⟩, _, ⟨fits, rfl⟩, ok⟩ := ok
  refine ⟨_, ?_, ok⟩
  constructor
  · exact valid
  · simp [supply, Ref.toPlace, evm_simp] at fits ⊢
    bv_omega
  · simp [balance, balancesAt, Ref.toPlace, evm_simp, State.read_write_of_ne] at enough ⊢
    bv_omega
  · intro a ne
    simp [balance, balancesAt, Ref.toPlace, evm_simp, State.read_write_of_ne, ne]
  · intro τ q notBalances notSupply
    have toHolder := Place.ne_of_not_within notBalances [.key (Ty.address.encode b)]
    have toSupply := Place.ne_of_not_within notSupply []
    simp only [balancesAt, Ref.toPlace, evm_simp] at toHolder toSupply ⊢
    simp [evm_simp, State.read_write_of_ne, toHolder, toSupply]
  · cases h : t.region <;> rfl
  · cases h : t.region <;> rfl

theorem mintTo_ok (t : StoreOf State) (a : Authority) (c : Context) (s post : Omegyu.State)
    (to : Address) (amount : U256) {path : List Step}
    (ht : (t (V := Ty.denote)).path.eval c = .ok path)
    (ok : (IMint.mint.sig.implement (ι := ι) (mintTo t a)).call (to, amount, ()) c s =
      .ok ((), post)) :
    a.Allows (ι := ι) c s ∧ to ≠ 0 ∧ Minted s post ((t (V := Ty.denote)).toPlace path) to amount := by
  have ok := Method.call_ok ok
  simp only [mintTo, evm_simp] at ok
  obtain ⟨passed, ok⟩ := a.authorize_ok ok
  obtain ⟨_, minted, done⟩ := mint_ok ht rfl rfl ok
  cases done
  exact ⟨passed, minted.valid, minted⟩

theorem burnOwn_ok (t : StoreOf State) (a : Authority) (c : Context) (s post : Omegyu.State)
    (amount : U256) {path : List Step}
    (ht : (t (V := Ty.denote)).path.eval c = .ok path)
    (ok : (IBurn.burn.sig.implement (ι := ι) (burnOwn t a)).call (amount, ()) c s =
      .ok ((), post)) :
    a.Allows (ι := ι) c s ∧ Burned s post ((t (V := Ty.denote)).toPlace path) c.caller amount := by
  have ok := Method.call_ok ok
  simp only [burnOwn, evm_simp] at ok
  obtain ⟨passed, ok⟩ := a.authorize_ok ok
  obtain ⟨_, burned, done⟩ := burn_ok ht rfl rfl ok
  cases done
  exact ⟨passed, burned⟩

/-- Approvals replace a single entry. They cannot mint, spend or move tokens. -/
structure Approved (s post : Omegyu.State) (p : Place (Shape.of State))
    (owner spender : Address) (amount : U256) : Prop where
  valid : owner ≠ 0 ∧ spender ≠ 0
  set : allowance post p owner spender = amount
  others : ∀ a b, a ≠ owner ∨ b ≠ spender → allowance post p a b = allowance s p a b
  frame : ∀ {τ : Ty} (q : Place (.value τ)), ¬q.Within (allowancesAt p) → post.get q = s.get q
  external : post.others = s.others
  logged : post.logs = ⟨Event.Approval.decl, (owner, spender, amount, ())⟩ :: s.logs

variable (t : StoreOf State) {path : List Step} {c : Context} {s post : Omegyu.State}
  {result : Bool} {owner to : Address} {amount : U256}

theorem approve_ok (ht : (t (V := Ty.denote)).path.eval c = .ok path)
    (ok : (IERC20.approve.sig.implement (ι := ι) (approve t)).call (to, amount, ()) c s =
      .ok (result, post)) :
    result = true ∧ Approved s post ((t (V := Ty.denote)).toPlace path) c.caller to amount := by
  have ok := Method.call_ok ok
  simp only [approve, evm_simp, ht] at ok
  simp [evm_simp] at ok
  obtain ⟨src, dst, rfl, rfl⟩ := ok
  refine ⟨rfl, ⟨⟨src, dst⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [allowance, allowancesAt, Ref.toPlace, evm_simp]
  · intro a b different
    rcases different with ha | hb
    · simp [allowance, allowancesAt, Ref.toPlace, evm_simp, ha]
    · simp [allowance, allowancesAt, Ref.toPlace, evm_simp, hb]
  · intro τ q other
    have outside := Place.ne_of_not_within other
      [.key (Ty.address.encode c.caller), .key (Ty.address.encode to)]
    simp only [allowancesAt, Ref.toPlace, evm_simp] at outside ⊢
    simp [evm_simp, State.read_write_of_ne, outside]
  · cases (t (V := Ty.denote)).region <;> rfl
  · cases (t (V := Ty.denote)).region <;> rfl

theorem transfer_ok {hooks : Hooks} (check : hooks.Check)
    (ht : (t (V := Ty.denote)).path.eval c = .ok path)
    (ok : (IERC20.transfer.sig.implement (ι := ι) (transfer hooks t)).call (to, amount, ()) c s =
      .ok (result, post)) :
    result = true ∧ Moved s post ((t (V := Ty.denote)).toPlace path) c.caller to amount := by
  have ok := Method.call_ok ok
  simp only [transfer, evm_simp] at ok
  obtain ⟨_, moved, done⟩ := move_ok check ht rfl rfl rfl ok
  simp [evm_simp] at done
  obtain ⟨rfl, rfl⟩ := done
  exact ⟨rfl, moved⟩

/-- Delegation has both effects on the same ledger. No external callback
can intervene under the hook's check premise. -/
theorem transferFrom_ok {hooks : Hooks} (check : hooks.Check)
    (ht : (t (V := Ty.denote)).path.eval c = .ok path)
    (ok : (IERC20.transferFrom.sig.implement (ι := ι) (transferFrom hooks t)).call
      (owner, to, amount, ()) c s = .ok (result, post)) :
    result = true ∧ ∃ mid,
      Spent s mid ((t (V := Ty.denote)).toPlace path) owner c.caller amount ∧
      Moved mid post ((t (V := Ty.denote)).toPlace path) owner to amount := by
  have ok := Method.call_ok ok
  simp only [transferFrom, evm_simp] at ok
  obtain ⟨_, spent, ok⟩ := spend_ok ht rfl rfl rfl ok
  obtain ⟨_, moved, done⟩ := move_ok check ht rfl rfl rfl ok
  simp [evm_simp] at done
  obtain ⟨rfl, rfl⟩ := done
  exact ⟨rfl, _, spent, moved⟩

/-- Every option set provides the same six ERC-20 methods. -/
theorem module_implements (t : StoreOf State) (options : Options) :
    IERC20.interface.ImplementedBy (module (ι := ι) t options).methods :=
  Module.implements_append_left (Module.implements_append_left (Module.implements_append_left
    (Interface.Handlers.module_implements _ _ (by decide)) _) _) _

/-- The exact installed interface, including all and only the selected extensions. -/
theorem routes (t : StoreOf State) (o : Options) :
    (module (ι := ι) t o).methods.map Method.sig = IERC20.interface ++
      (if o.metadata.isSome then IERC20Metadata.interface else []) ++
      (if o.mint.isSome then IMint.interface else []) ++
      (if o.burn.isSome then IBurn.interface else []) := by
  obtain ⟨hooks, info, mint, burn⟩ := o
  cases info <;> cases mint <;> cases burn <;> rfl

end Omegyu.Std.ERC20
