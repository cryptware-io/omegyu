import Omegyu.Dsl.Budgets
import Omegyu.Std.ERC.Interfaces.ERC20
import Omegyu.Std.Security.Restricted

/-!
# Check an ERC-20 balance or spending allowance

A wallet can display two balances side by side and check what a spender
can draw from one of them. Each query trusts the token's answers.
The token may still refuse a transfer.
-/

namespace Examples.TokenReader

open Omegyu Omegyu.Dsl Omegyu.Std

structure Balances where
  primary : U256
  selected : U256
  deriving Value

structure IReader where
  balance (owner : Address) : View U256
  spendable (token owner spender : Address) : View U256
  balances (token owner : Address) : View Balances
  deriving Interface

def setup : Action [Address] Address := fun token => pure token

def impl : IReader.Impl where
  balance owner := do
    let token ← immutable Address
    (IERC20.Handle.mk token).balanceOf owner
  spendable token owner spender := do
    let asset := IERC20.Handle.mk token
    let balance ← asset.balanceOf owner
    let allowance ← asset.allowance owner spender
    return if balance < allowance then balance else allowance
  balances token owner := do
    let primary ← immutable Address
    let a ← (IERC20.Handle.mk primary).balanceOf owner
    let b ← (IERC20.Handle.mk token).balanceOf owner
    return .mk a b

def contract : RestrictedContract :=
  impl.module.deployed "TokenReader" setup
    |>.restrict (fun (token : Address) => .methods token [IERC20.balanceOf.sig])
      (rules := [
        .on IReader.spendable.sig fun _ token _ _ =>
          .methods token [IERC20.balanceOf.sig, IERC20.allowance.sig],
        .on IReader.balances.sig fun primary token _ =>
          .methods primary [IERC20.balanceOf.sig] ∪ .methods token [IERC20.balanceOf.sig] ])

-- Each read returns one word on success. A token can revert with a longer reply.
def certified := certify_equations contract [
  .method IReader.balance.sig (.replies { fixed := 5_419, rate := 3, memory := 2, stack := 9 }),
  .method IReader.spendable.sig (.replies { fixed := 10_757, rate := 3, memory := 3, stack := 11 }),
  .method IReader.balances.sig (.replies { fixed := 10_747, rate := 3, memory := 2, stack := 10 }) ]

end Examples.TokenReader
