import Omegyu.Logic.Handler
import Examples.Upgrades.Release
import Omegyu.Std.ERC.UUPS.Law

/-! # A proxy with an executor and a fixed upgrade destination

With a passing control, returning the candidate as executor broke
`routes`. Recording the executor as candidate broke `approved`. Reversing
either the executor or the target check broke `upgraded`.
-/

namespace Examples.Release

open Omegyu Omegyu.Std

theorem routes : contract.entries.map Method.sig =
    [plan.sig, IERC1822Proxiable.proxiableUUID.sig, IUUPS.UPGRADE_INTERFACE_VERSION.sig,
      IUUPS.upgradeToAndCall.sig, IRelease.executor.sig, IRelease.candidate.sig] ∧
    contract.receive = none ∧
    ∀ (c : Context) (s : State),
      (contract.handler IRelease.executor.sig).run c s = .ok (s.get Approval.Roots.executor.place, s) ∧
      (contract.handler IRelease.candidate.sig).run c s = .ok (s.get Approval.Roots.candidate.place, s) :=
  ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

variable {c : Context} {s post : State}

theorem approved {executor candidate : Address}
    (ok : (contract.handler plan.sig).run executor candidate c s = .ok ((), post)) :
    UUPS.Delegated c s ∧ executor ≠ 0 ∧ candidate ≠ 0 ∧
    s.get Initializable.version.place = 0 ∧ post.get Initializable.version.place = 1 ∧
    post.get Approval.Roots.executor.place = executor ∧ post.get Approval.Roots.candidate.place = candidate := by
  let args : Args Ty.denote [.address, .address] := (.var executor, .var candidate, ())
  change (UUPS.launch (Initializable.run args plan.parts).toUnit).toUnit.run c s = _ at ok
  simp [UUPS.launch, UUPS.onlyProxy, immutable, evm_simp] at ok
  split at ok <;> simp [evm_simp] at ok
  split at ok <;> try contradiction
  obtain ⟨⟨⟨⟩, _⟩, passed, eq⟩ := (Except.bind_eq_ok _ _ _).mp ok
  cases eq
  obtain ⟨_, zero, mid, done, rfl⟩ := Initializable.began passed
  simp [args, plan, Initializable.run, evm_simp] at done
  obtain ⟨⟨valid, live⟩, rfl⟩ := done
  refine ⟨⟨by assumption, by assumption⟩, valid, live, zero,
    Initializable.completed_version _ _, ?_⟩
  simp [Initializable.completed, Initializable.version, evm_simp]

theorem upgraded {target : Address} {data : Bytes} (small : data.length < 2 ^ 256)
    (ok : (contract.handler IUUPS.upgradeToAndCall.sig).run target data c s = .ok ((), post)) :
    UUPS.Delegated c s ∧ c.caller ≠ 0 ∧ c.caller = s.get Approval.Roots.executor.place ∧
    target = s.get Approval.Roots.candidate.place ∧ UUPS.supportsSlot c s target ∧
    ERC1967Proxy.active post = target := by
  obtain ⟨delegated, prior, authorized, done⟩ :=
    UUPS.checked c s authorizeUpgrade target data post small ok
  simp [authorizeUpgrade, evm_simp] at authorized
  obtain ⟨⟨live, executor⟩, approvedTarget, rfl⟩ := authorized
  exact ⟨delegated, live, executor, approvedTarget, done.1, done.2.2.1⟩

end Examples.Release
