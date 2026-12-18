import Omegyu.Evm.Block

/-!
# Indexed input bounds

The supplied history starts at the parent. The 256th ancestor is
visible even if more hashes are supplied. Heights and blob indices
are never truncated to a machine-sized index.

Isolated mutations with the original proofs and a passing control:

| Change | Rejected by |
|---|---|
| Exclude the 256th ancestor or skip the parent | `hashAt_ancestor` |
| Accept the 257th ancestor | `hashAt_outside` |
| Start at blob index one | `blobHash_at` |
| Return one for a missing blob | `blobHash_outside` |
-/

namespace Omegyu.Evm

/-- A known hash at an eligible depth is the answer at that height. -/
theorem Block.hashAt_ancestor (b : Block) (height : U256) (i : Nat) (hash : U256)
    (atHeight : height.toNat + (i + 1) = b.number.toNat) (recent : i < 256)
    (known : b.history[i]? = some hash) : b.hashAt height = hash := by
  have depth : b.number.toNat - height.toNat = i + 1 := by omega
  simp [hashAt, depth, show i + 1 ≤ 256 by omega, known]

/-- Current, future and older heights return zero regardless of the
contents or length of the history. -/
theorem Block.hashAt_outside (b : Block) (height : U256)
    (outside : b.number.toNat ≤ height.toNat ∨ height.toNat + 256 < b.number.toNat) :
    b.hashAt height = 0 := by
  simp only [hashAt]
  split
  · omega
  · rfl

/-- Blob hashes are indexed from the first entry in transaction order. -/
theorem Transaction.blobHash_at (tx : Transaction) (i : U256)
    (inside : i.toNat < tx.blobHashes.length) : tx.blobHash i = tx.blobHashes[i.toNat] := by
  simp [blobHash, List.getElem?_eq_getElem inside]

theorem Transaction.blobHash_outside (tx : Transaction) (i : U256)
    (past : tx.blobHashes.length ≤ i.toNat) : tx.blobHash i = 0 := by
  simp [blobHash, List.getElem?_eq_none past]

end Omegyu.Evm
