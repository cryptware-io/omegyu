import Omegyu.Std.Crypto.Merkle.RangeLaw
import Omegyu.Std.Crypto.Merkle.SparseLaw

/-!
# Construction, inclusion and verification laws for Merkle trees

The original proofs checked. Each of these changes failed a proof.

* Tree construction. Look up leaf zero, exchange replacement branches,
  offset the path length, omit a carry, drop the right bag or shift the peak boundary.
* Paths. Hash leaves once, reverse the sort order, invert the depth check,
  read only bit zero or reverse the children.
* Sparse trees. Flip either mask case, read the key as a mask, mix a live
  node into the vacant hash, return that hash or change the leaf tag.
* Mountain ranges. Reverse either side of the bag or change the root tag.
-/
