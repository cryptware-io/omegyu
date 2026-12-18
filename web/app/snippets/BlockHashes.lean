import Omegyu.Dsl.Deriving.Interface
import Omegyu.Std.History.Law
import Omegyu.Logic.Handler
import Omegyu.Compile.Law.Inventory

/-!
# Two ways to read an ancestor

The history call assumes the deployed EIP-2935 contract and sufficient
gas. Supply the parent first. The same inputs feed the BLOCKHASH opcode.

With the original proofs passing, changing recent to a write method
broke routes. Subtracting one from its input broke recent_parent.
Adding one to the archive query broke archived_grandparent.
-/

namespace BlockHashes

open Omegyu Omegyu.Dsl Omegyu.Std

structure API where
  recent (height : U256) : View Bytes32
  archived (height : U256) : View Bytes32
  deriving Interface

def impl : API.Impl where
  recent height := pure (blockHash height)
  archived height := History.read height

def contract : Contract := impl.module.deployed "BlockHashes"

theorem routes : Compile.Dispatch contract
    [{ API.recent.sig with mutability := .view },
     { API.archived.sig with mutability := .view }] :=
  { methods := rfl, receive := rfl }

variable (c : Context) (s : State) (parent grandparent : U256)

/-- At block 1,000 the opcode returns the hash of block 999. -/
theorem recent_parent :
    (contract.handler API.recent.sig).run 999
      (c.withHistory 1000 [parent, grandparent]) s = .ok (parent, s) := by
  change (impl.recent (.var 999)).toStmt.run _ _ = _
  simp [impl, blockHash, Context.withHistory, evm_simp, Evm.Block.hashAt]
  rfl

/-- The same history gives the static call the hash of block 998. -/
theorem archived_grandparent (ordinary : c.self ≠ Evm.Prague.SystemCall.sender) :
    (contract.handler API.archived.sig).run 998
      (c.withHistory 1000 [parent, grandparent]) s = .ok (grandparent, s) := by
  change (History.read (.var 998)).toStmt.run _ _ = _
  exact History.read_ancestor .ret c ordinary (height := 998)
    (number := 1000) (parents := [parent, grandparent]) (activation := 0)
    (e := .var 998) rfl 1 (by decide) (by decide) rfl (by decide)

end BlockHashes
