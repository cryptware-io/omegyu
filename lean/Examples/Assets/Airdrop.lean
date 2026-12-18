import Omegyu.Dsl.Budgets
import Omegyu.Dsl.Arguments
import Omegyu.Std.Data.Bitmap
import Omegyu.Std.Security.Lock
import Omegyu.Std.Crypto.Merkle
import Omegyu.Std.Finance.Settlement

/-!
# A fixed ERC-20 distribution with permissionless relayers

Publish the allocations as an OpenZeppelin standard tree of
`(uint256 index, address account, uint256 amount)`. Use one index per
allocation and fund the contract before claims start. Anyone can pay
gas. Only the account in the leaf receives the tokens.
-/

namespace Examples.Airdrop

open Omegyu Omegyu.Dsl Omegyu.Std

structure Config where
  token : Address
  root : Bytes32
  deriving Value

structure IAirdrop where
  claim (index : U256) (account : Address) (amount : U256) (proof : Array Bytes32) : Call Unit
  isClaimed (index : U256) : View Bool
  token : View Address
  merkleRoot : View Bytes32
  deriving Interface

inductive Error where
  | InvalidToken
  | AlreadyClaimed
  | InvalidProof
  deriving Errors

inductive Event where
  | Claimed (index : Indexed U256) (account : Indexed Address) (amount : U256)
  deriving Events

def claims : StoreOf Bitmap := Store.root _

def setup : Action [Address, Bytes32] Config := fun token root => do
  require token != 0 else Error.revert .InvalidToken
  return .mk token root

def allocation : Formula [U256, Address, U256] Bytes32 := fun index account amount =>
  Merkle.standardLeaf (ABI.encode (index, account, amount))

/-- Compute the same leaf off chain. -/
def entitlement (i : U256) (account : Address) (amount : U256) : U256 :=
  Merkle.leafHash (Bytes.unpack [i, account.toWord, amount])

/-- Reject duplicate indices before publishing a distribution. -/
def distribution? (rows : Array (U256 × Address × U256)) : Option Merkle.Binary := do
  let mut seen : Std.HashSet U256 := ∅
  for (index, _, _) in rows do
    guard (!seen.contains index)
    seen := seen.insert index
  Merkle.Binary.ofArray? (rows.map fun (i, who, amount) => entitlement i who amount)

def impl : IAirdrop.Impl where
  claim index account amount proof := do
    require !(← claims.get index) else Error.revert .AlreadyClaimed
    let cfg ← immutable Config
    let leaf := allocation index account amount
    require (← Merkle.binary Merkle.keccak cfg.root leaf proof) else Error.revert .InvalidProof
    claims.set index
    Settlement.pay .contract cfg.token account amount
    Event.emit (.Claimed index account amount)
  isClaimed index := claims.get index
  token := do
    let cfg ← immutable Config
    return cfg.token
  merkleRoot := do
    let cfg ← immutable Config
    return cfg.root

def contract : RestrictedContract :=
  impl.module.deployed "Airdrop" setup
    |>.around Lock.mutations
    |>.restrict fun (cfg : Config) => .methods cfg.token [IERC20.transfer.sig]

-- Bound every claim with up to 32 siblings. Add the token's gas separately.
def certified := certify_equations contract [
  .method IAirdrop.claim.sig 32 (.replies fun siblings =>
    { fixed := 30_415 + 788 * siblings, rate := 3, memory := 12 + 8 * siblings, stack := 31 }),
  .method IAirdrop.isClaimed.sig (.total 2_400),
  .method IAirdrop.token.sig (.total 150),
  .method IAirdrop.merkleRoot.sig (.total 170) ]

end Examples.Airdrop
