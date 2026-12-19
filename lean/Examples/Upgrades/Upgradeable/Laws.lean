import Omegyu.Logic.Handler
import Omegyu.Logic.Index
import Omegyu.Logic.Ownership
import Examples.Upgrades.Upgradeable
import Omegyu.Std.ERC.UUPS.Deployment

/-!
# The two installed counter versions

Controls passed. Returning zero or dropping reset broke `routes`.
Returning zero also broke `read`. Capturing the deployer address broke
`identified`. Incrementing by two or dropping the owner check broke
`incremented`. Resetting to one broke `reset`. Attempts to overwrite the
implementation or owner, or to delegate directly, failed ownership
elaboration. Omitting the counter root failed the revision check.
Crediting one instead of the supplied amount broke `migrated`.
-/

namespace Examples.Upgradeable

open Omegyu Omegyu.Std Omegyu.Dsl

abbrev second := revision.contract

/-- The entries of the first version, as methods that read the
implementation's own address. -/
abbrev initial : List (Method UUPS.Self) := first.entries

theorem routes :
    initial = UUPS.module.methods ++
      [ICounter.count.sig.implement Counter.store.count.load,
       ICounter.increment.sig.implement counter.increment] ∧
    second.entries = initial ++ [IReset.reset.sig.implement extension.reset,
      IReset.migrateV2.sig.implement extension.migrateV2] ∧
    first.claims = UUPS.claims ∧ second.claims = UUPS.claims ∧
    first.receive = none ∧ second.receive = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem initializes : UUPS.Routes first ∧ UUPS.Routes second :=
  ⟨⟨rfl, rfl, by decide +kernel⟩, ⟨rfl, rfl, by decide +kernel⟩⟩

variable (c : Context) (s post : State)

/-- Each version installs the address it is deployed at. -/
theorem identified :
    (Fn.apply first.ctor ()).run c s = .ok (toVal (UUPS.Self.mk c.self), s) ∧
    (Fn.apply second.ctor ()).run c s = .ok (toVal (UUPS.Self.mk c.self), s) := ⟨rfl, rfl⟩

def value (st : State) : U256 := st.get Counter.Roots.count.place

theorem read : (first.handler ICounter.count.sig).run c s = .ok (value s, s) ∧
    (second.handler ICounter.count.sig).run c s = .ok (value s, s) := ⟨rfl, rfl⟩

theorem incremented
    (ok : (first.handler ICounter.increment.sig).run c s = .ok ((), post) ∨
      (second.handler ICounter.increment.sig).run c s = .ok ((), post)) :
    Ownable.entitled c.caller (s.get UUPS.location.fst) ∧
    (value post).toNat = (value s).toNat + 1 ∧
    ERC1967Proxy.active post = ERC1967Proxy.active s := by
  have done : (ICounter.increment.sig.implement counter.increment).call () c s =
      .ok ((), post) := ok.elim id id
  have done := Method.call_ok done
  simp [counter, evm_simp, UUPS.onlyOwner] at done
  by_cases h : Ownable.entitled c.caller (s.get UUPS.location.fst)
  all_goals simp [UUPS.location, evm_simp] at h
  all_goals simp [evm_simp, UUPS.roles, h] at done
  obtain ⟨_, ⟨fits, rfl⟩, rfl⟩ := done
  refine ⟨h, ?_, ?_⟩
  · simp [value, evm_simp, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt fits
  · simp [ERC1967Proxy.active, evm_simp]

theorem reset (ok : (second.handler IReset.reset.sig).run c s = .ok ((), post)) :
    Ownable.entitled c.caller (s.get UUPS.location.fst) ∧ value post = 0 ∧
    ERC1967Proxy.active post = ERC1967Proxy.active s := by
  change (IReset.reset.sig.implement extension.reset).call () c s = _ at ok
  have ok := Method.call_ok ok
  simp [extension, evm_simp, UUPS.onlyOwner] at ok
  by_cases h : Ownable.entitled c.caller (s.get UUPS.location.fst)
  all_goals simp [UUPS.location, evm_simp] at h
  all_goals simp [evm_simp, UUPS.roles, h] at ok
  cases ok
  exact ⟨h, by simp [value, evm_simp]; rfl, by simp [ERC1967Proxy.active, evm_simp]⟩

theorem migrated (extra : U256)
    (ok : (second.handler IReset.migrateV2.sig).run extra c s = .ok ((), post)) :
    UUPS.Delegated c s ∧ Ownable.entitled c.caller (s.get UUPS.location.fst) ∧
    s.get Initializable.version.place = 1 ∧ post.get Initializable.version.place = 2 ∧
    (value post).toNat = (value s).toNat + extra.toNat ∧
    ERC1967Proxy.active post = ERC1967Proxy.active s := by
  change (extension.migrateV2 (.var extra)).toUnit.run c s = .ok ((), post) at ok
  let action : Code Ty.denote UUPS.Self Unit := credit (.var extra)
  change (UUPS.transition toV2 action.toUnit).toUnit.run c s = .ok ((), post) at ok
  obtain ⟨active, entitled, before, after, mid, ran, rfl⟩ :=
    UUPS.migrated c s toV2 action.toUnit post ok
  simp [action, credit, Initializable.version, evm_simp] at ran
  obtain ⟨_, ⟨fits, rfl⟩, rfl⟩ := ran
  refine ⟨active, entitled, before, after, ?_, ?_⟩
  · simp [Initializable.completed, Initializable.version, value, evm_simp, BitVec.toNat_add]
    exact fits
  · simp [Initializable.completed, Initializable.version, ERC1967Proxy.active, evm_simp]

end Examples.Upgradeable
