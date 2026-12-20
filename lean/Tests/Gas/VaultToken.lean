import Omegyu.Std.ERC.Vault.Law.Protocol
import Tests.Gas.Transaction

/-! # A vault and its asset on one Prague chain of receipts -/

namespace Tests.Gas.VaultToken

open Omegyu Evm.Gas Omegyu.Std
open Omegyu.Std.Vault (budgets)
open Transaction (initial sender tx)

private def run (w : Evm.World) (t : Envelope) : Except String (Receipt t) := do
  let .ok r := transact Compile.Calls.prague.oracle t {} w
    | throw "invalid transaction or unresolved request"
  return r

private def invoke (to : Address) (sig : Sig) (args : List U256) : Envelope :=
  tx (some to) (Omegyu.Request.method sig args).data

private def checkWord {t : Envelope} (r : Receipt t) (n : U256) : Except String Unit := do
  let .returned bytes := r.answer.result.visible | throw "expected one return word"
  unless bytes == wordBytes [n] do throw "wrong ABI result"

private def balances (world : Evm.World) (asset vault : Address) (paid : U256) :
    Except String Unit := do
  checkWord (← run world (invoke asset IERC20.balanceOf.sig [sender.toWord])) (1000 - paid)
  checkWord (← run world (invoke asset IERC20.balanceOf.sig [vault.toWord])) paid
  checkWord (← run world (invoke asset IERC20.allowance.sig [sender.toWord, vault.toWord])) (200 - paid)
  checkWord (← run world (invoke vault IERC20.balanceOf.sig [sender.toWord])) (1_000_000 * paid)
  checkWord (← run world (invoke vault IERC20.totalSupply.sig [])) (1_000_000 * paid)
  checkWord (← run world (invoke vault IERC4626.totalAssets.sig [])) paid

private def checkDeposit (price : FrameCost) {t : Envelope} (r : Receipt t) : Except String Unit := do
  unless decide (price.budget.Holds 0 r.events) &&
      r.events.gross ≤ price.bound.total.gas && r.stack ≤ price.bound.total.stack &&
      r.memory ≤ price.bound.total.memory && r.otherGas > 0 &&
      r.otherGas ≤ price.children.gas &&
      (r.events.usage 0).gas ≤ price.own.localGas do throw "linked resource bound"

private def depositPrice {asset : Address} {caps : List Compile.MethodLimit}
    (p : Vault.Pricing asset caps) :=
  (p.table.get IERC4626.deposit.sig
    (show IERC4626.deposit.sig ∈ Vault.contract.methods.map Method.sig by decide +kernel)).price

private def scenario : Except String Unit := do
  let asset := (tx none).target initial
  let c ← budgets asset
  let token := c.payments.token
  let deposit := depositPrice c
  let mint ← run initial { tx none (token.build.program.creation ++ wordBytes [1000])
    with gas := 8_000_000 }
  unless mint.success && mint.target == asset &&
      (mint.settled.account asset).code == (token.endpoint ()).code do throw "token deployment"
  let create ← run mint.settled { tx none (c.vault.build.program.creation ++ wordBytes [asset.toWord])
    with gas := 8_000_000 }
  let vault := create.target
  unless create.success && (create.settled.account vault).code == c.pool.code do
    throw "vault runtime or immutable mismatch"
  checkWord (← run create.settled (invoke vault IERC4626.asset.sig [])) asset.toWord
  let decimals ← (token.endpoint ()).methodCost IERC20Metadata.decimals.sig
  unless Compile.Deployment.otherGas create > 0 &&
      Compile.Deployment.otherGas create ≤ decimals.price.bound.total.gas do
    throw "constructor metadata call"
  let approved ← run create.settled (invoke asset IERC20.approve.sig [vault.toWord, 200])
  checkWord approved 1
  let rows := c.table.rows
  unless rows.length == 26 do throw "update the documented inventory"
  -- Read each selector against the same funded state. Some zero-valued
  -- requests revert, and those receipts are covered by the same prices.
  for (sig, price) in rows do
    let probe := invoke vault sig (List.replicate sig.params.length 0)
    let r ← run approved.settled { probe with gas := probe.intrinsic .prague + price.bound.total.gas }
    unless decide (price.budget.Holds 0 r.events) && r.own.gas ≤ price.own.localGas &&
        r.otherGas ≤ price.children.gas && r.stack ≤ price.bound.total.stack &&
        r.memory ≤ price.bound.total.memory && !Evm.Fork.failed r.answer.result &&
        r.gasUsed == max (Evm.Fork.prague.fees.floor probe)
          (probe.intrinsic .prague + r.own.gas + r.otherGas - r.refund) do
      throw s!"invalid linked price for {sig.name}"
  let input := invoke vault IERC4626.deposit.sig [100, sender.toWord]
  let call := { input with gas := input.intrinsic .prague + deposit.bound.total.gas }
  let first ← run approved.settled call
  let repeatCall ← run first.settled call
  let denied ← run repeatCall.settled call
  for r in [first, repeatCall, denied] do checkDeposit deposit r
  checkWord first 100_000_000
  checkWord repeatCall 100_000_000
  let .reverted data := denied.answer.result.visible | throw "expected an allowance error"
  unless data.size > 0 do throw "lost the token error"
  balances first.settled asset vault 100
  balances repeatCall.settled asset vault 200
  balances denied.settled asset vault 200
  -- Direct transfers create a surplus. Share transfers only change ownership.
  let extra ← run denied.settled (invoke asset IERC20.transfer.sig [vault.toWord, 7])
  checkWord extra 1
  let gift ← run extra.settled (invoke vault IERC20.transfer.sig [42, 30_000_000])
  checkWord gift 1
  let refused ← run gift.settled (invoke asset IERC20.transferFrom.sig [vault.toWord, 42, 1])
  let .reverted _ := refused.answer.result.visible | throw "the vault never approved a spender"
  let withdraw ← run refused.settled (invoke vault IERC4626.withdraw.sig
    [25, sender.toWord, sender.toWord])
  checkWord withdraw 25_000_000
  checkWord (← run withdraw.settled (invoke asset IERC20.balanceOf.sig [vault.toWord])) 182
  checkWord (← run withdraw.settled (invoke asset IERC20.balanceOf.sig [sender.toWord])) 818
  checkWord (← run withdraw.settled (invoke vault IERC4626.totalAssets.sig [])) 175
  checkWord (← run withdraw.settled (invoke vault IERC20.balanceOf.sig [42])) 30_000_000
  checkWord (← run withdraw.settled (invoke vault IERC20.balanceOf.sig [sender.toWord])) 145_000_000
  checkWord (← run withdraw.settled (invoke vault IERC20.totalSupply.sig [])) 175_000_000
  unless c.payments.collect.price.bound.total == ⟨68_754, 13, 4⟩ &&
      deposit.own.localGas == 77_298 &&
      deposit.bound.total == ⟨146_052, 26, 7⟩ do throw "update the documented equation"
  let other ← budgets vault
  unless other.pool.code != c.pool.code && (depositPrice other).bound == deposit.bound do
    throw "the asset must change the immutable binding but preserve the budget"

/- Test-only callers pass the destination as an argument. Both calls
forward the available gas. Only the second callee caps its own child. -/
namespace Client

open Dsl Examples.Wrapped

structure API where
  invest (vault : Address) (assets : U256) : Call U256
  redeem (wrapped : Address) (amount : U256) : Call Unit
  deriving Interface

def impl : API.Impl where
  invest vault assets := do
    let pool : IERC4626.Handle _ := ⟨vault⟩
    pool.deposit assets self
  redeem wrapped amount := do
    let token : IWrapped.Handle _ := ⟨wrapped⟩
    token.withdraw amount

def contract : Contract := impl.module.deployed "Client"

def nested (vault asset : Address) (gas replyWords : Nat) : Except String (FrameCost × FrameCost) := do
  let caller ← contract.certify
  let pool ← Vault.contract.certify
  let token := Compile.Dependency.external (calls := .prague)
    asset IERC20.transferFrom.sig gas replyWords
  let deposit ← (pool.endpoint (asset, 24, ())).methodCost IERC4626.deposit.sig token
  let invest ← (caller.endpoint ()).methodCost API.invest.sig (deposit.atAddress vault)
  return (invest.price, deposit.price)

def limited (wallet : Address) : Except String FrameCost := do
  let caller ← contract.certify
  let wrapped ← Examples.Wrapped.certified
  let withdraw ← (wrapped.endpoint ()).methodCost IWrapped.withdraw.sig
  let redeem ← (caller.endpoint ()).methodCost API.redeem.sig (withdraw.atAddress wallet)
  return redeem.price

end Client

private def nesting : Except String Unit := do
  let p ← budgets 43
  let caller ← Client.contract.certify
  let deposit := p.method (vault := 42) (by decide) IERC4626.deposit.sig
  let invest ← (caller.endpoint ()).methodCost Client.API.invest.sig deposit.dependency
  unless invest.price.children.gas == 146_052 && invest.price.bound.total.gas == 151_481 do
    throw "the caller must include the linked vault and token bills"
  for x in [50_000, 60_000] do
    let (f, g) ← Client.nested 42 43 x 4
    unless f.own.localGas == 5429 && g.own.localGas == 77_298 &&
        g.children.gas == x && f.children.gas == g.bound.total.gas &&
        f.bound.total.gas == 82_727 + x do
      throw "lost or duplicated the innermost bill"
  let (long, _) ← Client.nested 42 43 50_000 32
  unless long.own.memory ≥ 32 && long.bound.total.gas > 132_727 do
    throw "revert data did not reach the outer frame"
  let capped ← Client.limited 42
  unless capped.children.gas == 80_710 && capped.bound.total.gas == 86_219 do
    throw "expected a fixed total including the innermost stipend"

/--
error: deposit exceeds its linked limits.
  Declared 146051 total, 26 stack, 7 memory
  Inferred 146052 total, 26 stack, 7 memory
  Gas breakdown 77298 local + 68754 in children
-/
#guard_msgs in
example := certify_links Vault.certifyWithToken 42 [
  .method IERC4626.deposit.sig (.total 146_051) ]

private def limitsChecked : Except String Unit := do
  let p ← budgets 42
  let table := p.table.toMethodTable
  let ok := fun caps => (table.check caps).isOk
  unless ok [.method IERC4626.deposit.sig (.plusCalls 77_298)] &&
      !ok [.method IERC4626.deposit.sig (.plusCalls 77_297)] &&
      !ok [.method IERC4626.deposit.sig { memory := 6 }] &&
      !ok [.method IERC4626.deposit.sig { stack := 25 }] &&
      !ok [.method { IERC4626.deposit.sig with result := .unit } (.total 200_000)] do
    throw "unexpected decision for a linked limit"

def tests : List Test :=
  [⟨"linked vault: declaration checks", limitsChecked⟩,
   ⟨"linked vault: deploy, approve, check all methods and roll back a failed collection", scenario⟩,
   ⟨"linked vault: propagate foreign spending, large replies and capped child costs", nesting⟩]

end Tests.Gas.VaultToken
