import Omegyu.Logic.Handler
import Examples.Access.ManagedToken.Proxy
import Examples.Access.ManagedToken.Laws
import Omegyu.Std.ERC.ERC1967Proxy.Deployment
import Omegyu.Std.Security.Initializable.Law
import Omegyu.Logic.Create3

/-! # Atomic managed-token issuance

The implementation selected by the deployer must resolve to this code.
The factory never supplies the deployment relay as owner. Addresses
and mapping isolation rely on Keccak separation for the keys used.

With passing controls, returning the caller directly broke `issued`.
Returning the factory's address as the prediction broke `prediction`.
Changes to shared issuance and pause setup broke `created` in Laws.
-/

namespace Examples.ManagedToken

open Omegyu Omegyu.Dsl Omegyu.Std

/-- The signature of the method that sets a proxy up:
`initialize(address,uint256)`, the arguments of the token's constructor. -/
abbrev init : Sig := Initializable.sig [Address, U256]

def start : Method .unit := proxy.handler init

theorem proxy_routes : proxy.entries = start :: contract.entries ∧ proxy.receive = none ∧
    start.sig = init ∧ proxy.calls = [] := ⟨rfl, rfl, rfl, rfl⟩

def Fresh (s : Omegyu.State) (a : Address) : Prop :=
  (s.root Ownable.State).pendingOwner = 0 ∧ (s.root ERC20.State).totalSupply = 0 ∧
    (s.root ERC20.State).balances a = 0

def Issued (s : Omegyu.State) (a : Address) (n : U256) : Prop :=
  a ≠ 0 ∧ s.get Initializable.version.place = 1 ∧ (s.root Ownable.State).owner = a ∧
    (s.root Ownable.State).pendingOwner = 0 ∧ (s.root ERC20.State).totalSupply = n ∧
    (s.root ERC20.State).balances a = n ∧ s.get Pausable.flag.place = false

theorem configured {admin : Address} {amount : U256} {c : Context} {s post : State}
    (fresh : Fresh s admin) (ok : start.run admin amount c s = .ok ((), post)) :
    c.oracle.hasCode c.self (s.account c.self c.self) = false ∧
    s.get Initializable.version.place = 0 ∧ Issued post admin amount := by
  obtain ⟨dead, zero, _, mid, done, rfl⟩ :=
    Initializable.initialized (κ := .unit) token (admin, amount, ()) ok
  have ready : Fresh (s.set Initializable.version.place Initializable.busy) admin := by
    simp only [Fresh, token_eq, ← ERC20.supply_eq_view, ← ERC20.balance_eq_view, pending_get,
      ERC20.supply, ERC20.balance, ERC20.balancesAt, tokenAt, Initializable.version,
      evm_simp] at fresh ⊢
    simpa [evm_simp] using fresh
  obtain ⟨valid, owner, pending, supply, balance, pause⟩ :=
    created admin amount c _ mid ready.1 ready.2.1 ready.2.2 done
  refine ⟨dead, zero, valid, Initializable.completed_version _ _, ?_⟩
  simp only [token_eq, ← ERC20.supply_eq_view, ← ERC20.balance_eq_view, pending_get,
    owner_get, ERC20.supply, ERC20.balance, ERC20.balancesAt, tokenAt, Initializable.completed,
    Initializable.version, evm_simp] at owner pending supply balance pause ⊢
  simp [evm_simp, owner, pending, supply, balance, pause]

open ERC1967Proxy

def data (admin : Address) (amount : U256) := input start (admin, amount, ())

theorem routed : Routed proxy start := ⟨rfl, rfl, by decide +kernel⟩

theorem bootstrapped {admin target : Address} {amount : U256}
    {c : Context} {s post : State} {w : World} {depth : Nat}
    (oracle : c.oracle = w.oracle (depth + 1))
    (installed : w.lookup target ((entry s target (data admin amount)).account c.self target) =
      some proxy.respond)
    (fresh : Fresh s admin)
    (ok : (Fn.apply bootstrap.ctor (target, (data admin amount).data.toList, ())).run c s =
      .ok ((), post)) : active post = target ∧ Issued post admin amount := by
  obtain ⟨same, frame, _, _, _, h⟩ := invoked c s post target proxy start (admin, amount, ())
    w depth oracle installed routed (by decide) (by exact (by decide : 4 + 32 * 2 < 2 ^ 256)) ok
  have ready : Fresh (entry s target (data admin amount)) admin := by
    simp only [Fresh, token_eq, ← ERC20.supply_eq_view, ← ERC20.balance_eq_view, pending_get,
      ERC20.supply, ERC20.balance, ERC20.balancesAt, tokenAt, evm_simp] at fresh ⊢
    simpa [entry, upgraded, evm_simp] using fresh
  erw [← Method.run_eq] at h
  exact ⟨same, (configured ready h).2.2⟩

namespace Factory

def key (who : Address) (id : U256) :=
  U256.ofBytes (Keccak.hash ⟨(Bytes.unpack [who.toWord, id]).toArray⟩)

private theorem salt_ok (c : Context) (id : U256) :
    (salt caller (.var id)).eval c = .ok (key c.caller id) := rfl

theorem prediction (image : Image) (c : Context) (s : State) (who : Address) (id : U256) :
    ((contract image).handler IFactory.predict.sig).run who id c s =
      .ok (Create3.predict c.self (key who id), s) := by
  have hash : (salt (.var who) (.var id)).eval c = .ok (key who id) := rfl
  change (Stmt.ret (Create3.atSalt self (salt (.var who) (.var id)))).run c s = _
  rw [Stmt.run, Create3.atSalt_ok rfl hash]
  rfl

def initBytes (image : Image) (target admin : Address) (amount : U256) :=
  (image.blueprint.code.creation ++ wordBytes
    (Values.encode [.address, .bytes] (target, (data admin amount).data.toList, ()))).data.toList

theorem issued (image : Image) (c : Context) (s post : State) (id amount : U256) (a : Address)
    (ok : ((contract image).handler IFactory.issue.sig).run id amount c s = .ok (a, post)) :
    Create3.Deployment c s (initBytes image (Ty.address.decode c.immutables) c.caller amount)
      (key c.caller id) 0 a post := by
  let target := Ty.address.decode c.immutables
  let args : Args Ty.denote init.params := (caller, .var amount, ())
  let code := image.blueprint.initCode (.var target, init.calldata args, ())
  have call : (init.calldata args).eval c = .ok (data c.caller amount).data.toList := by
    rw [Sig.calldata_ok]
    rfl
  have encoded : code.eval c = .ok (initBytes image target c.caller amount) := by
    unfold code
    erw [Blueprint.initCode_ok]
    change ((do
      let bytes ← (init.calldata args).eval c
      pure (target, bytes, ()) : Except Failure (Values [.address, .bytes])).map _) = _
    rw [call]
    rfl
  change (create3 code (salt caller (.var id)) (.const 0)).toStmt.run c s = .ok (a, post) at ok
  obtain ⟨_, _, dep, tail⟩ := Create3.deployed encoded (salt_ok c id)
    (v := .const 0) rfl (use := Stmt.ret) ok
  cases tail
  exact dep

end Factory

end Examples.ManagedToken
