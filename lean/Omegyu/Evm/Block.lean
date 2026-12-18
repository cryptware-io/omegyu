import Omegyu.Data.Word

/-!
# Block and transaction inputs

All call frames in a transaction read the same block. Source evaluation,
intermediate code and the EVM carry this record unchanged.
-/

namespace Omegyu.Evm

/-- The block a transaction runs in. -/
structure Block where
  number : U256 := 1
  timestamp : U256 := 1
  chainId : U256 := 1
  basefee : U256 := 0
  blobbasefee : U256 := 0
  gasLimit : U256 := 30000000
  prevrandao : U256 := 0
  coinbase : Address := 0
  /-- Parent first. A partial history supplies zero for missing entries. -/
  history : List U256 := []
  deriving Inhabited

/-- BLOCKHASH sees only the preceding 256 blocks. Compare as naturals
so a future height cannot wrap into the window. -/
def Block.hashAt (b : Block) (height : U256) : U256 :=
  let depth := b.number.toNat - height.toNat
  if 0 < depth ∧ depth ≤ 256 then b.history[depth - 1]?.getD 0 else 0

/-- The GAS word in the reference machine. The metered interpreter
replaces it with the exact gas remaining after the instruction. -/
def referenceGasWord : U256 := BitVec.ofNat 256 (1 <<< 62)

/-- Unclipped child budget. Only CALL and CALLCODE pass a payment. -/
def requestedGas (operand : U256) (payment : U256 := 0) : Nat :=
  operand.toNat + if payment = 0 then 0 else 2300

/-- A chain-native operation can return exact bytes or signal failure.
A root evaluation without a budget supplies none. A nested invocation
supplies the gas requested, including any value stipend. -/
abbrev Native := Option Nat → List UInt8 → Option {bs : List UInt8 // bs.length < 2 ^ 64}

/-- Validate the result of a host function before it can supply a reply. -/
def Native.checked (f : Option Nat → List UInt8 → Option (List UInt8)) : Native :=
    fun budget input => do
  let bs ← f budget input
  if h : bs.length < 2 ^ 64 then some ⟨bs, h⟩ else none

/-- The flag and exact bytes observable via STATICCALL. -/
def Native.inspect (run : Native) (input : List UInt8)
    (budget : Option Nat := some referenceGasWord.toNat) : Bool × List UInt8 :=
  match run budget input with
  | some output => (true, output.val)
  | none => (false, [])

/-- Execution inputs shared across frames of one transaction. The host
provides the effective gas price and versioned hashes in transaction order. -/
structure Transaction where
  gasPrice : U256 := 0
  blobHashes : List U256 := []
  /-- Supplied by the executing chain. The default has no native accounts. -/
  precompiles : Address → Option Native := fun _ => none
  deriving Inhabited

/-- BLOBHASH returns zero beyond the transaction's blob list. -/
def Transaction.blobHash (tx : Transaction) (i : U256) : U256 :=
  tx.blobHashes[i.toNat]?.getD 0

end Omegyu.Evm
