import Omegyu.Dsl.Budgets
import Omegyu.Std.Finance.Settlement
import Omegyu.Std.Security.Lock

/-!
# Refundable ERC-20 escrow

The buyer deploys the escrow, approves it at the token and can fund it
in installments. Before the deadline only the buyer can release the
balance to the seller. From the deadline on, anyone can trigger a refund
to the buyer. A release clears the balance. Funding can resume until expiry.

Use a token that credits the full transfer and reports success truthfully.
Unsolicited transfers do not increase the amount owed.
-/

namespace Examples.Escrow

open Omegyu Omegyu.Dsl Omegyu.Std

structure Terms where
  token : Address
  buyer : Address
  seller : Address
  expiry : U256
  deriving Value

structure IEscrow where
  terms : View Terms
  balance : View U256
  fund (amount : U256) : Call Unit
  settle : Call Unit
  deriving Interface

inductive Error where
  | InvalidTerms
  | NotBuyer
  | Expired
  | ZeroAmount
  deriving Errors

inductive Event where
  | Funded (amount : U256)
  | Settled (recipient : Indexed Address) (amount : U256)
  deriving Events

def held : Root (.value U256) := { name := "Escrow.held" }

def setup : Action [Address, Address, U256] Terms := fun token seller expiry => do
  require token != 0 && seller != 0 && seller != self && timestamp < expiry else
    Error.revert .InvalidTerms
  return .mk token caller seller expiry

def impl : IEscrow.Impl where
  terms := immutable Terms
  balance := held.ref.load
  fund amount := do
    let t ← immutable Terms
    require caller == t.buyer else Error.revert .NotBuyer
    require timestamp < t.expiry else Error.revert .Expired
    require amount != 0 else Error.revert .ZeroAmount
    held.ref += amount
    Settlement.collect t.token amount
    Event.emit (.Funded amount)
  settle := do
    let t ← immutable Terms
    let expired := t.expiry ≤ timestamp
    require expired || caller == t.buyer else Error.revert .NotBuyer
    let amount ← held.ref.load
    require amount != 0 else Error.revert .ZeroAmount
    held.ref ≔ 0
    let recipient ← if expired then t.buyer else t.seller
    Settlement.pay .contract t.token recipient amount
    Event.emit (.Settled recipient amount)

def contract : RestrictedContract :=
  impl.module.deployed "Escrow" setup
    |>.around Lock.mutations
    |>.restrict fun (terms : Terms) =>
      .methods terms.token [IERC20.transferFrom.sig, IERC20.transfer.sig]

-- For r reply words, fund costs at most 29,053 + 3r, memory expansion and child gas.
def certified := certify_equations contract [
  .method IEscrow.terms.sig (.total 110),
  .method IEscrow.balance.sig (.total 2_300),
  .method IEscrow.fund.sig (.replies { fixed := 29_053, rate := 3, memory := 4, stack := 12 }),
  .method IEscrow.settle.sig (.replies { fixed := 12_319, rate := 3, memory := 4, stack := 16 }) ]

end Examples.Escrow
