import Examples.Assets.TokenReader.Laws
import Examples.Assets.Escrow
import Omegyu.Std.Immutable.Law
import Omegyu.Std.ERC.Token
import Tests.Gas.Calls

/-! # General permissions and argument-dependent overrides -/

namespace Tests.Restricted

open Omegyu Omegyu.Dsl Omegyu.Std Examples.TokenReader

-- The fallback admits both of these reads. The override prevents the
-- second method from falling back to the default token.
private def useDefault : IReader.Impl :=
  { balance := impl.balance
    spendable := fun _ owner _ => impl.balance owner
    balances := fun _ owner => do
      let a ← impl.balance owner
      return .mk a a }

private def fallback (token : Address) : Surface := .methods token [IERC20.balanceOf.sig]

private def both : RestrictedContract :=
  (useDefault.module.deployed "Reader" setup).restrict fallback

/-- error: Could not prove that `spendable` may call `balanceOf`. -/
#guard_msgs (substring := true) in
example : RestrictedContract :=
  both.restrict fallback (rules := [
    .on IReader.spendable.sig fun _ token _ _ =>
      .methods token [IERC20.balanceOf.sig, IERC20.allowance.sig] ])

/-- error: Could not prove that `balance` may call `balanceOf`. -/
#guard_msgs (substring := true) in
example : RestrictedContract :=
  both.restrict fallback (rules := [.on IReader.balance.sig fun _ _ => {}])

-- Reversing two same-typed arguments must still fail.
private def reader : Contract := contract

private def balances : Surface.Rule reader Address :=
  .on IReader.balances.sig fun primary token _ =>
    fallback primary ∪ fallback token

/-- error: Could not prove that `spendable` may call `balanceOf`. -/
#guard_msgs (substring := true) in
example : RestrictedContract :=
  reader.restrict fallback (rules := [balances,
    .on IReader.spendable.sig fun _ _ owner _ =>
      .methods owner [IERC20.balanceOf.sig, IERC20.allowance.sig] ])

/-- error: Could not prove that `spendable` may call `allowance`. -/
#guard_msgs (substring := true) in
example : RestrictedContract :=
  reader.restrict fallback (rules := [balances,
    .on IReader.spendable.sig fun _ token _ _ => .methods token [IERC20.balanceOf.sig] ])

private def spending : Surface.Rule reader Address :=
  .on IReader.spendable.sig fun _ token _ _ =>
    .methods token [IERC20.balanceOf.sig, IERC20.allowance.sig]

/-- error: Specify at most one override per method. -/
#guard_msgs (substring := true) in
example : RestrictedContract :=
  reader.restrict fallback (rules := [spending, spending, balances])

/-- error: Check that this method implements the specified signature. -/
#guard_msgs (substring := true) in
example : Surface.Rule reader Address := .on IERC20.balanceOf.sig fun _ _ => {}

/-- error: Check that this method implements the specified signature. -/
#guard_msgs (substring := true) in
example : Surface.Rule reader Address :=
  .on { IReader.balance.sig with mutability := .nonpayable } fun _ _ => {}

/-- error: Use the constructor result type or Context for the policy. -/
#guard_msgs (substring := true) in
example : RestrictedContract :=
  both.restrict (fun (t : Examples.Escrow.Terms) => fallback t.token)

/-- error: Could not prove that `balances` may call `balanceOf`. -/
#guard_msgs (substring := true) in
example : RestrictedContract :=
  reader.restrict fallback (rules := [spending,
    .on IReader.balances.sig fun _ token _ => fallback token ])

-- With no general permission, annotate the configuration once. A method
-- with no arguments still receives the constructor result.
open Examples.Escrow in
example : RestrictedContract :=
  Examples.Escrow.contract.restrict (rules := [
    .on IEscrow.fund.sig fun (terms : Terms) _ => .methods terms.token [IERC20.transferFrom.sig],
    .on IEscrow.settle.sig fun terms => .methods terms.token [IERC20.transfer.sig] ])

-- A custom signature predicate can require a decision after proving the
-- destination by reflexivity. The other branch grants no rights on this token.
private def exceptAllowance (token : Address) : Surface where
  methodsAllowed to value sig := to = token ∧ value = 0 ∧ sig ≠ IERC20.allowance.sig

example (token other : Address) :
    (fallback other ∪ exceptAllowance token).methodsAllowed token 0 IERC20.balanceOf.sig := by
  fail_if_success
    have : (fallback other ∪ exceptAllowance token).methodsAllowed token 0 IERC20.allowance.sig := by
      prove_call_permission
  prove_call_permission

-- A named proof can discharge the same obligation as automatic derivation.
example : RestrictedContract :=
  reader.restrict fallback (rules := [spending, balances]) (proof := contract.restricted)

example (c : Context) (t : Examples.Escrow.Terms) :
    (c.withImmutable Examples.Escrow.contract t).immutable Examples.Escrow.Terms = t :=
  c.immutable_withImmutable Examples.Escrow.contract t

example (c : Context) (owner token spender : Address) :
    contract.runtime.forCall IReader.balance.sig (owner, ()) c =
      Surface.methods (c.immutable Address) [IERC20.balanceOf.sig] ∧
    contract.runtime.forCall IReader.spendable.sig (token, owner, spender, ()) c =
      Surface.methods token [IERC20.balanceOf.sig, IERC20.allowance.sig] ∧
    contract.runtime.forCall IReader.balances.sig (token, owner, ()) c =
      fallback (c.immutable Address) ∪ fallback token := ⟨rfl, rfl, rfl⟩

example (c : Context) (asset oracle : Address) (data : Expr Ty.denote .bytes) :
    Stmt.Limited c (.methods asset [IERC20.transfer.sig] ∪ .readOnly [oracle])
      (.staticCall (.var oracle, data, ())) := by
  fail_if_success
    have : Stmt.Limited c (.methods asset [IERC20.transfer.sig] ∪ .readOnly [oracle])
        (.staticCall (.var asset, data, ())) := by restrict_calls
  restrict_calls

open Gas.Transaction in
/-- Execute the compiled reader against two tokens with different balances.
The allowance binds on the first read, then the balance binds. -/
def scenario : Test := {
  name := "method permissions: default token and caller-selected token"
  check := do
    let code ← Token.contract.build
    let issue := fun (supply : U256) =>
      { tx none (code.program.creation ++ wordBytes [supply]) with gas := 6_000_000 }
    let a := (← code.bill (issue 1000) {} initial).receipt
    let b := (← code.bill (issue 50) {} a.settled).receipt
    let image ← contract.build
    let deployed := (← image.bill (tx none (image.program.creation ++ wordBytes [a.target.toWord]))
      {} b.settled).receipt
    expect "created" (a.success && b.success && deployed.success) true
    let spender : Address := 0xb0b
    let read := Gas.invoke (to := deployed.target)
    let w ← read deployed.settled IReader.balance.sig (sender, ()) (some [1000])
    let w ← read w IReader.balances.sig (b.target, sender, ()) (some [1000, 50])
    let w ← read w IReader.balances.sig (a.target, sender, ()) (some [1000, 1000])
    let w ← Gas.invoke w b.target IERC20.approve.sig (spender, 30, ()) (some [1])
    let args := (b.target, sender, spender, ())
    let w ← read w IReader.spendable.sig args (some [30])
    let w ← Gas.invoke w b.target IERC20.approve.sig (spender, 80, ()) (some [1])
    let w ← read w IReader.spendable.sig args (some [50])
    let _ ← read w IReader.spendable.sig (a.target, sender, spender, ()) (some [0]) }

end Tests.Restricted
