import Examples.Access.ManagedLimit
import Omegyu.Logic.Handler
import Omegyu.Compile.Law.Inventory
import Omegyu.Std.Security.AccessManaged.Law
import Omegyu.Std.Security.Initializable.Law

/-! # Authorization of the installed limit setter

Adding a public method broke `public_api`. In isolated runs with a
passing control, ignoring the supplied limit
broke `changed`. Replacing the public getter with zero broke `routes`
and `read`. Leaving the setter unguarded broke `routes`. Writing the
reserved flag or authority directly from the constructor or setter
failed the ownership check. Passing the caller to the setup hook broke
`created` and `configured`. So did, on 2026-12-19, taking the authority
from the caller with `Part.on`. Adding a proxy method broke `proxy_routes`.
-/

namespace Examples.ManagedLimit

open Omegyu Omegyu.Std Omegyu.Std.AccessManaged

/-- The only entry points are the three access-management methods,
`limit` and `setLimit`. There is no receiver for empty calldata. -/
theorem public_api :
    Compile.Dispatch contract (IAccessManaged.interface ++ ILimit.interface) :=
  { methods := rfl, receive := rfl }

/-- The installed setter runs the manager's guard. The contract can
query the manager and consume a scheduled operation, but cannot pay ether. -/
theorem routes :
    contract.entries = administration.methods ++
      [protect (ILimit.limit.sig.implement cap.ref.load),
       protect (ILimit.setLimit.sig.implement impl.setLimit)] ∧
    contract.receive = none ∧ contract.claims = [authorityClaim, flagClaim] ∧
    contract.calls =
      [.method IAccessManager.canCall.sig, .method IAccessManager.consumeScheduledOp.sig] ∧
    contract.pays = false := by
  exact ⟨rfl, rfl, rfl, by decide +kernel, rfl⟩

theorem created (c : Context) (s : State) (a : Address) :
    let result := (Fn.apply contract.ctor (a, ())).run c s
    if valid c s a then Updated s a result else result = .error (rejected a) := by
  have eq : (Fn.apply contract.ctor (a, ())).run c s =
      (init (ι := .unit) (.var a)).toUnit.run c s := by
    change (Stmt.bind (τ := .unit) (init (ι := .unit) (.var a)).toUnit
      (fun _ => .ret (.const ()))).run c s = _
    generalize (init (V := Ty.denote) (ι := .unit) (.var a)).toUnit = st
    simp only [evm_simp]
    cases st.run c s <;> rfl
  rw [eq]
  exact initialized c s a

theorem proxy_routes :
    proxy.entries = Initializable.entry limit :: contract.entries ∧
    proxy.receive = none ∧ proxy.calls = contract.calls := ⟨rfl, rfl, by decide +kernel⟩

theorem configured (c : Context) (s post : State) (a : Address)
    (external : a ≠ c.self)
    (ok : (proxy.handler (Initializable.sig [Address])).run a c s = .ok ((), post)) :
    c.oracle.hasCode c.self (s.account c.self c.self) = false ∧
    s.get Initializable.version.place = 0 ∧ post.get Initializable.version.place = 1 ∧
    valid c s a ∧ current post = a := by
  obtain ⟨dead, zero, one, mid, done, rfl⟩ :=
    Initializable.initialized (κ := .unit) limit (a, ()) ok
  refine ⟨dead, zero, one, ?_⟩
  change (Stmt.bind (τ := .unit) (init (.var a)).toUnit (fun _ => .ret (.const ()))).indexed.run
    c _ = _ at done
  simp [init, hasCode, Initializable.version, Stmt.indexed, evm_simp] at done
  obtain ⟨⟨nz, live⟩, rfl⟩ := done
  refine ⟨⟨nz, ?_⟩, ?_⟩
  · simpa [State.account, State.write, external] using live
  · simp [current, Initializable.completed, Initializable.version, manager, evm_simp]

/-- Reading the limit returns its stored value and leaves all state unchanged. -/
theorem read (c : Context) (s : State) :
    (contract.handler ILimit.limit.sig).run c s = .ok (s.get cap.place, s) := rfl

/-- A successful update stores the requested value. The manager authorized
the change, and the write preserves the authority and scheduling flag. -/
theorem changed (c : Context) (s post : State) (x : U256)
    (success : (contract.handler ILimit.setLimit.sig).run x c s = .ok ((), post)) :
    post.get cap.place = x ∧
    ∃ before, Authorized c s (ILimit.setLimit.sig.implement (ι := .unit) impl.setLimit) before ∧
      current post = current before ∧ active post = active before := by
  obtain ⟨before, allowed, ran⟩ := authorized c s
    (ILimit.setLimit.sig.implement impl.setLimit) (by decide) (x, ()) () post success
  simp only [impl, evm_simp] at ran
  cases ran
  refine ⟨by simp [evm_simp], before, allowed, ?_, ?_⟩
  · simp [current, evm_simp, cap, manager]
  · simp [active, evm_simp, cap, consuming]

end Examples.ManagedLimit
