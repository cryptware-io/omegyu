import Omegyu.Dsl.Notation
import Omegyu.Std.Crypto.Merkle.Tree

/-!
# Membership proofs with bottom-up siblings

A verifier returns false for a root mismatch. Invalid proof shapes revert.
Each ordered path reads the low bit of the index first. Use a leaf encoding
disjoint from internal nodes. Bind every fact the proof authorizes.
-/

namespace Omegyu.Std.Merkle

open Omegyu.Dsl

abbrev Hash := Formula [Bytes32, Bytes32] Bytes32

inductive Error where
  | InvalidProof
  deriving Errors

/-- Keccak of the two 32-byte hashes in order. -/
def keccak : Hash := fun l r => (l.asWord.packBE ++ r.asWord.packBE).keccak

/-- OpenZeppelin's standard tree hashes each ABI-encoded leaf twice. -/
def standardLeaf : Formula [Bytes] Bytes32 := fun payload => payload.keccak.asWord.packBE.keccak

def parent (hash : Hash) : Formula [Bool, Bytes32, Bytes32] Bytes32 :=
  fun right current sibling =>
    hash (if right then sibling else current) (if right then current else sibling)

def sorted (hash : Hash) : Hash := fun l r => parent hash (l.asWord > r.asWord) l r

def bit : Formula [U256, U256] Bool := fun bits i => ((bits >>> i) &&& 1) == 1

/-- Fold a path starting at a leaf or an authenticated subtree. -/
def path (hash : Hash) : Action [U256, Bytes32, Array Bytes32] Bytes32 :=
  fun index leaf siblings =>
    forRange siblings.count leaf fun i current => do
      let sibling ← siblings[i]
      return parent hash (bit index i) current sibling

/-- A sorted-pair tree authenticates the leaf. Include its index in the
leaf if position matters to the application. -/
def binary (hash : Hash := keccak) : Action [Bytes32, Bytes32, Array Bytes32] Bool :=
  fun root leaf siblings => do
    let result ← path (sorted hash) 0 leaf siblings
    return result == root

def depth (height : Height) : Formula [] U256 := .const (BitVec.ofNat 256 height.val)

/-- An ordered tree with exactly 2^height leaves. -/
def perfect (height : Height) (hash : Hash := keccak) :
    Action [Bytes32, U256, Bytes32, Array Bytes32] Bool :=
  fun root index leaf siblings => do
    require siblings.count == depth height && (index >>> depth height) == 0
      else Error.revert .InvalidProof
    let result ← path hash index leaf siblings
    return result == root

namespace Sparse

/-- Zero is the empty leaf. Occupied leaves use a 65-byte preimage. -/
def entry : Formula [U256, Bytes32] Bytes32 :=
  fun key value => (raw [1] ++ key.packBE ++ value.asWord.packBE).keccak

structure Cursor where
  digest : Bytes32
  vacant : Bytes32
  used : U256
  deriving Value

def advance (hash : Hash) :
    Action [U256, U256, Array Bytes32, U256, Cursor] Cursor :=
  fun key mask siblings i cursor => do
    let supplied ← bit mask i
    require !supplied || cursor.used < siblings.count else Error.revert .InvalidProof
    let sibling ← if supplied then siblings[cursor.used] else cursor.vacant
    require !supplied || sibling != cursor.vacant else Error.revert .InvalidProof
    return Cursor.Expr.mk (parent hash (bit key i) cursor.digest sibling)
      (hash cursor.vacant cursor.vacant) (if supplied then cursor.used + 1 else cursor.used)

/-- A set bit supplies the sibling at this height. A clear bit selects
the root of the empty subtree. Reject redundant and unused witnesses. -/
def verify (height : Height) (hash : Hash) :
    Action [Bytes32, U256, Bytes32, U256, Array Bytes32] Bool :=
  fun root key leaf mask siblings => do
    require (key >>> depth height) == 0 && (mask >>> depth height) == 0
      else Error.revert .InvalidProof
    let result ← forRange (depth height)
        (Cursor.Expr.mk leaf 0 0) (advance hash key mask siblings)
    require result.used == siblings.count else Error.revert .InvalidProof
    return result.digest == root

def member (height : Height := 256) (hash : Hash := keccak) :
    Action [Bytes32, U256, Bytes32, U256, Array Bytes32] Bool :=
  fun root key value mask siblings => verify height hash root key (entry key value) mask siblings

def absent (height : Height := 256) (hash : Hash := keccak) :
    Action [Bytes32, U256, U256, Array Bytes32] Bool :=
  fun root key mask siblings => verify height hash root key 0 mask siblings

end Sparse

namespace MountainRange

structure Peaks where
  remaining : U256
  digest : Bytes32
  deriving Value

/-- Bind the number of leaves and distinguish a bagged root from a node. -/
def commit : Formula [U256, Bytes32] Bytes32 :=
  fun leaves bag => (raw [2] ++ leaves.packBE ++ bag.asWord.packBE).keccak

def addLeft (hash : Hash) : Action [Array Bytes32, U256, Peaks] Peaks :=
  fun left i acc => do
    require acc.remaining != 0 else Error.revert .InvalidProof
    let rest ← acc.remaining &&& (acc.remaining - 1)
    return Peaks.Expr.mk rest (hash left[i] acc.digest)

/-- A forest of perfect trees, one per set bit of the leaf count. The
highest bit where count and index differ selects the peak. Supply one
bag for peaks to the right (zero if absent), then left peaks nearest
first. Bag by hashing each left peak with the bag to its right. -/
def verify (hash : Hash := keccak) :
    Action [Bytes32, U256, U256, Bytes32, Array Bytes32, Bytes32, Array Bytes32] Bool :=
  fun root leaves index leaf siblings right left => do
    let h ← siblings.count
    let above ← leaves >>> h
    require index < leaves && ((index >>> h) ^^^ above) == 1 else Error.revert .InvalidProof
    let peak ← path hash index leaf siblings
    let hasRight ← (above <<< h) != leaves
    require hasRight || right.asWord == 0 else Error.revert .InvalidProof
    let bag ← if hasRight then hash peak right else peak
    let result ← forRange left.count (Peaks.Expr.mk (above >>> 1) bag)
        (addLeft hash left)
    require result.remaining == 0 else Error.revert .InvalidProof
    return commit leaves result.digest == root

end MountainRange
end Omegyu.Std.Merkle
