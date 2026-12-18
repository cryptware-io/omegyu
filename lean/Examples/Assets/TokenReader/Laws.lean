import Examples.Assets.TokenReader
import Omegyu.Compile.Law.Inventory
import Omegyu.Logic.Handler
import Omegyu.Logic.Simp
import Omegyu.Std.Security.Restricted.Law

/-! # Which token answers a wallet's queries

With passing controls, repeating a route broke `routes`. Reading the
caller's balance broke `balance`. Taking the larger amount broke
`spendable`. Allowing `approve` broke both frame proofs.
-/

namespace Examples.TokenReader

open Omegyu Omegyu.Std

theorem routes : Compile.Dispatch contract
    [{ IReader.balance.sig with mutability := .view },
     { IReader.spendable.sig with mutability := .view },
     { IReader.balances.sig with mutability := .view }] :=
  { methods := rfl, receive := rfl }

variable (c : Context) (s : State) (owner token spender : Address)

/-- The wallet can rely on the selected token's two responses alone,
even when the default token would give different answers. -/
theorem spendable_frame {a b : Oracle}
    (agree : (Surface.methods token [IERC20.balanceOf.sig, IERC20.allowance.sig]).Agree c a b) :
    (contract.handler IReader.spendable.sig).run token owner spender (c.within b) s =
      (contract.handler IReader.spendable.sig).run token owner spender (c.within a) s :=
  contract.restricted.frame _ (contract.handler_mem IReader.spendable.sig)
    (token, owner, spender, ()) c agree s

/-- Only the configured token and the selected token can affect the pair. -/
theorem balances_frame {a b : Oracle}
    (agree : (Surface.methods (c.immutable Address) [IERC20.balanceOf.sig] ∪
      Surface.methods token [IERC20.balanceOf.sig]).Agree c a b) :
    (contract.handler IReader.balances.sig).run token owner (c.within b) s =
      (contract.handler IReader.balances.sig).run token owner (c.within a) s :=
  contract.restricted.frame _ (contract.handler_mem IReader.balances.sig)
    (token, owner, ()) c agree s

/-- The selected token answered this exact zero-value read and the
returned words decoded as an unsigned amount. -/
def reports (asset : Address) (sig : Sig) (args : Values sig.params) (amount : U256) : Prop :=
  ∃ words after, c.oracle.respond c.toEnv
    ⟨asset, 0, .method sig (Values.encode sig.params args)⟩ s = .ok (words, after) ∧
    received .u256 words = .ok amount

attribute [-evm_simp] received in
/-- A successful balance query reads the configured token and preserves the state. -/
theorem balance {amount : U256} {post : State}
    (ok : (contract.handler IReader.balance.sig).run owner c s = .ok (amount, post)) :
    reports c s (c.immutable Address) IERC20.balanceOf.sig (owner, ()) amount ∧ post = s := by
  change (impl.balance (.var owner)).toStmt.run c s = _ at ok
  simp only [impl, Code.toStmt, evm_simp] at ok
  simp [Except.ok_bind] at ok
  obtain ⟨⟨words, after⟩, reply, tail⟩ := (Except.bind_eq_ok ..).mp ok
  obtain ⟨value, decoded, done⟩ := (Except.bind_eq_ok ..).mp tail
  cases done
  exact ⟨⟨words, after, reply, decoded⟩, rfl⟩

attribute [-evm_simp] received in
/-- The result is the smaller of the two reported limits. -/
theorem spendable {amount : U256} {post : State}
    (ok : (contract.handler IReader.spendable.sig).run token owner spender c s = .ok (amount, post)) :
    (∃ balance allowance,
      reports c s token IERC20.balanceOf.sig (owner, ()) balance ∧
      reports c s token IERC20.allowance.sig (owner, spender, ()) allowance ∧
      amount.toNat = min balance.toNat allowance.toNat) ∧ post = s := by
  change (impl.spendable (.var token) (.var owner) (.var spender)).toStmt.run c s = _ at ok
  simp only [impl, Code.toStmt, evm_simp] at ok
  simp [Except.ok_bind] at ok
  obtain ⟨⟨ws, after⟩, first, tail⟩ := (Except.bind_eq_ok ..).mp ok
  obtain ⟨bal, read, tail⟩ := (Except.bind_eq_ok ..).mp tail
  obtain ⟨⟨xs, final⟩, second, tail⟩ := (Except.bind_eq_ok ..).mp tail
  obtain ⟨limit, decoded, tail⟩ := (Except.bind_eq_ok ..).mp tail
  obtain ⟨out, smaller, done⟩ := (Except.bind_eq_ok ..).mp tail
  cases done
  refine ⟨⟨bal, limit, ⟨ws, after, first, read⟩, ⟨xs, final, second, decoded⟩, ?_⟩, rfl⟩
  split at smaller <;> cases smaller <;> bv_omega

end Examples.TokenReader
