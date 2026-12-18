import Omegyu.Dsl.Notation
import Omegyu.Evm.Prague.History

/-!
# Reading historical block hashes

Use `blockHash height` for the opcode and `let hash ← History.read height`
for a static call to the EIP-2935 system contract. The latter requires
32 bytes of return data. A successful call to an empty account therefore
cannot supply a hash.
-/

namespace Omegyu

namespace Std.History

open Dsl
export Evm.Prague.History (address window)

inductive Error where
  | HistoryUnavailable
  deriving Errors

def read : Action [U256] Bytes32 := fun height => do
  let (ok, out) ← staticCall (.const address) height.packBE
  require ok else Error.revert .HistoryUnavailable
  require out.length == 32 else Error.revert .HistoryUnavailable
  val (out.chunk 0).asBytes32

/-- Source assumption for an ordinary caller with enough gas. Before
activation the address has no code. A static update by the privileged
sender fails. Raw calls must supply exactly one big-endian word. -/
def reply (d : Dispatch) (input : Bytes) (activation : Nat) : Bool × Bytes :=
  if d.number.toNat < activation then (true, [])
  else if d.self = Evm.Prague.SystemCall.sender ∨ input.length ≠ 32 then (false, [])
  else match Evm.Prague.History.lookup d.toBlock (Bytes.toWord input) activation with
    | some hash => (true, Bytes.ofWord hash)
    | none => (false, [])

end Std.History

/-- Supply one parent-first history to the opcode and system contract.
Model only unbounded static calls to the history address. Keep all
other external assumptions, including explicitly capped calls. -/
def Context.withHistory (c : Context) (number : U256) (parents : List U256)
    (activation : Nat := 0) : Context :=
  { c with number, history := parents, oracle := { c.oracle with
    staticCall := fun d target data s =>
      if target = Std.History.address ∧ d.gas = .all then Std.History.reply d data activation
      else c.oracle.staticCall d target data s } }

end Omegyu
