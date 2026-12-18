import Examples.Access.Delegation
import Omegyu.Logic.Handler
import Omegyu.Compile.Law.Inventory
import Omegyu.Std.Security.Restricted.Law
import Omegyu.Logic.Simp
import Omegyu.Logic.Derive

/-!
# Scope and lifetime of a delegation

With a passing control, turning the query into a write route broke
`routes`, extending authorization through the expiry second broke
`allowed`, and swapping owner and operator broke `grant`. Adding a token
collection failed the call restriction on `contract`.
-/

namespace Examples.Delegation

open Omegyu Omegyu.Std

theorem routes : Compile.Dispatch contract
    [{ IDelegation.grant.sig with mutability := .nonpayable },
     { IDelegation.allowed.sig with mutability := .view }] :=
  { methods := rfl, receive := rfl }

def deadline (s : State) (principal operator : Address) (scope : U256) : U256 :=
  (s.root Registry).grants principal operator scope

theorem allowed (c : Context) (s : State) (principal operator : Address) (scope : U256) :
    (contract.handler IDelegation.allowed.sig).run principal operator scope c s =
      .ok (decide (c.timestamp < deadline s principal operator scope), s) := by
  change (impl.allowed (.var principal) (.var operator) (.var scope)).toStmt.run c s = _
  simp only [impl, registry, evm_simp]
  rfl

theorem grant (c : Context) (s post : State) (operator : Address) (scope expiry : U256)
    (ok : (contract.handler IDelegation.grant.sig).run operator scope expiry c s = .ok ((), post)) :
    (∀ p op k, deadline post p op k =
      if p = c.caller ∧ op = operator ∧ k = scope then expiry else deadline s p op k) ∧
    post.logs = ⟨Event.Permission.decl, (c.caller, operator, scope, expiry, ())⟩ :: s.logs := by
  change (impl.grant (.var operator) (.var scope) (.var expiry)).toUnit.run c s = _ at ok
  simp only [impl, registry, evm_simp] at ok
  cases ok
  refine ⟨?_, rfl⟩
  intro p op k
  have get (x : State) (a b : Address) (j : U256) :
      deadline x a b j = x.get ((((Root.of Registry).place.get a).get b).get j) := rfl
  rw [get, get]
  simp [evm_simp]

end Examples.Delegation
