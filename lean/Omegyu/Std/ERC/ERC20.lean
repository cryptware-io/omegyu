import Omegyu.Std.ERC.Interfaces.ERC20
import Omegyu.Std.Security.Capability

/-!
# A fungible token

Balances, allowances and a supply. Transfers can use an application hook.
Minting and burning are internal operations. The optional public routes
are selected independently at assembly, each with an explicit authority.
The public burn operation can destroy only the caller's own balance.

The token's storage is a `State`, wherever its user puts it: every
operation takes its place `t`, so a contract keeps a token at a field of
its own state, two tokens side by side, or one per key of a mapping.

-/

namespace Omegyu.Std

structure IMint where
  mint (to : Address) (amount : U256) : Call Unit
  deriving Interface

structure IBurn where
  burn (amount : U256) : Call Unit
  deriving Interface

end Omegyu.Std

namespace Omegyu.Std.ERC20

open Omegyu.Dsl

/-- The token's storage. -/
structure State where
  totalSupply : U256
  balances : Address → U256
  allowances : Address → Address → U256
  deriving Storable

/-- What a contract adds to its token. -/
structure Hooks where
  /-- Runs before tokens move from one holder to another. -/
  beforeTransfer : Action [Address, Address, U256] Unit := fun _ _ _ => pure ()

variable {ι : Operand} {V : Ty → Type}

/-- Moves tokens between holders. -/
def move (hooks : Hooks) : Action.On State [Address, Address, U256] Unit :=
    fun t sender recipient amount => do
  hooks.beforeTransfer sender recipient amount
  require sender != 0 else Error.revert (.ERC20InvalidSender sender)
  require recipient != 0 else Error.revert (.ERC20InvalidReceiver recipient)
  let balance ← t.balances[sender].load
  require amount ≤ balance else Error.revert (.ERC20InsufficientBalance sender balance amount)
  t.balances[sender] ≔ balance - amount
  t.balances[recipient] += amount
  Event.emit (.Transfer sender recipient amount)

/-- Creates tokens for a holder. -/
def mint : Action.On State [Address, U256] Unit := fun t recipient amount => do
  require recipient != 0 else Error.revert (.ERC20InvalidReceiver recipient)
  t.totalSupply += amount
  t.balances[recipient] += amount
  Event.emit (.Transfer 0 recipient amount)

/-- Destroys tokens of a holder. -/
def burn : Action.On State [Address, U256] Unit := fun t holder amount => do
  require holder != 0 else Error.revert (.ERC20InvalidSender holder)
  let balance ← t.balances[holder].load
  require amount ≤ balance else Error.revert (.ERC20InsufficientBalance holder balance amount)
  t.balances[holder] ≔ balance - amount
  t.totalSupply -= amount
  Event.emit (.Transfer holder 0 amount)

def transfer (hooks : Hooks) : IERC20.transfer.On State := fun t recipient amount => do
  move hooks t caller recipient amount
  return true

def approve : IERC20.approve.On State := fun t spender amount => do
  require caller != 0 else Error.revert (.ERC20InvalidApprover caller)
  require spender != 0 else Error.revert (.ERC20InvalidSpender spender)
  t.allowances[caller][spender] ≔ amount
  Event.emit (.Approval caller spender amount)
  return true

/-- The largest allowance, which spending does not reduce. -/
def unlimited : Expr V .u256 := .const (BitVec.allOnes 256)

/-- Takes an amount from what a spender may move of a holder's tokens, unless
that is unlimited. -/
def spend : Action.On State [Address, Address, U256] Unit := fun t holder spender amount => do
  let allowed ← t.allowances[holder][spender].load
  if allowed != unlimited then
    require amount ≤ allowed else
      Error.revert (.ERC20InsufficientAllowance spender allowed amount)
    t.allowances[holder][spender] ≔ allowed - amount

def transferFrom (hooks : Hooks) : IERC20.transferFrom.On State :=
    fun t sender recipient amount => do
  spend t sender caller amount
  move hooks t sender recipient amount
  return true

/-- The methods of ERC-20 over the token at `t`, with the hooks before
tokens move. -/
def impl (t : StoreOf State) (hooks : Hooks) : IERC20.Impl where
  totalSupply := t.totalSupply.load
  balanceOf account := t.balances[account].load
  allowance owner spender := t.allowances[owner][spender].load
  transfer := transfer hooks t
  approve := approve t
  transferFrom := transferFrom hooks t

structure Metadata where
  name : String
  symbol : String
  decimals : U8 := 18

def metadata (info : Metadata) : IERC20Metadata.Impl where
  name := pure (text info.name)
  symbol := pure (text info.symbol)
  decimals := pure (.const info.decimals)

/-- These four choices are independent. No supply authority is implicit. -/
structure Options where
  hooks : Hooks := {}
  metadata : Option Metadata := none
  mint : Option Authority := none
  burn : Option Authority := none

def mintTo (t : StoreOf State) (authority : Authority) : IMint.mint.Handler :=
    fun to amount => do
  authority.authorize
  mint t to amount

def burnOwn (t : StoreOf State) (authority : Authority) : IBurn.burn.Handler :=
    fun amount => do
  authority.authorize
  burn t caller amount

def module (t : StoreOf State) (options : Options := {}) : Module ι :=
  (impl t options.hooks).module
    ++ Module.optional options.metadata (fun info => (metadata info).module)
    ++ Module.optional options.mint (fun a => IMint.Impl.Given.module { mint := mintTo t a })
    ++ Module.optional options.burn (fun a => IBurn.Impl.Given.module { burn := burnOwn t a })

end Omegyu.Std.ERC20
