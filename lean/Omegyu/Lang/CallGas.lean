import Omegyu.Evm.Block

/-!
# Gas forwarded to another account

The request is an operand of CALL, STATICCALL or DELEGATECALL. The EVM
limits it to all but one sixty-fourth of the available gas, then adds
a stipend for CALL with nonzero value. CREATE has no such operand.
-/

namespace Omegyu

/-- A call either reads GAS at the call site or requests a constant
number of gas units, before the EVM applies its cap and stipend. -/
inductive CallGas where
  | all
  | request (amount : Nat) (fits : amount < 2^256 := by decide)
  deriving DecidableEq, Repr, Inhabited

/-- The operand in the unmetered machine. A metered GAS instruction
instead reads the gas remaining in this frame. -/
def CallGas.word : CallGas → U256
  | .all => Evm.referenceGasWord
  | .request n _ => BitVec.ofNat 256 n

def CallGas.budget (gas : CallGas) (payment : U256 := 0) : Option Nat :=
  some (Evm.requestedGas gas.word payment)

/-- Reserve room for the 2300 gas stipend inside a recipient's limit.
For a zero payment the recipient gets at most `limit - 2300`. -/
def CallGas.withStipend (limit : Nat) (_enough : 2300 ≤ limit := by decide)
    (fits : limit - 2300 < 2^256 := by decide) : CallGas :=
  .request (limit - 2300) fits

end Omegyu
