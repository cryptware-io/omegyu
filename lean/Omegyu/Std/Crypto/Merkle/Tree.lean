import Omegyu.Crypto.Keccak
import Omegyu.Lang.Value
import Std.Data.TreeMap

/-!
# Building Merkle trees in Lean

A branch stores its children's roots. Its type records the computed
parent digest. An opening carries evidence that following its siblings
recovers the root. All hashes are big-endian words.
-/

namespace Omegyu.Std.Merkle

abbrev Height := Fin 257
abbrev Join := U256 → U256 → U256

def digest (bs : Bytes) : U256 := U256.ofBytes (Keccak.hash ⟨bs.toArray⟩)

def node (l r : U256) : U256 := digest (Bytes.ofWord l ++ Bytes.ofWord r)

def ordered (join : Join) (right : Bool) (a b : U256) :=
  if right then join b a else join a b

def sortPair (join : Join) (a b : U256) := ordered join (decide (b < a)) a b

def leafHash (payload : Bytes) := digest (Bytes.ofWord (digest payload))

def rebuild (join : Join) (index : U256) : Nat → U256 → List U256 → U256
  | _, leaf, [] => leaf
  | i, leaf, sib :: rest =>
    rebuild join index (i+1) (ordered join (index.getLsbD i) leaf sib) rest

theorem rebuild_append (join : Join) (index : U256) (i : Nat) (leaf : U256)
    (lower upper : List U256) :
    rebuild join index i leaf (lower ++ upper) =
      rebuild join index (i + lower.length) (rebuild join index i leaf lower) upper := by
  induction lower generalizing i leaf with
  | nil => simp [rebuild]
  | cons a rest ih =>
    simp only [List.cons_append, rebuild, ih, List.length_cons]
    congr 1
    omega

theorem rebuild_zero (join : Join) (path : List U256) (level : Nat) (leaf : U256) :
    rebuild join 0 level leaf path = path.foldl join leaf := by
  induction path generalizing level leaf with
  | nil => rfl
  | cons sib path ih =>
    rw [rebuild, ih, show (0 : U256).getLsbD level = false from BitVec.getLsbD_zero]
    rfl

theorem sortPair_comm (join : Join) (x y : U256) : sortPair join x y = sortPair join y x := by
  simp only [sortPair, ordered, decide_eq_true_eq, BitVec.lt_def]
  rcases Nat.lt_trichotomy x.toNat y.toNat with lt | eq | gt
  · simp [lt, Nat.not_lt.mpr (Nat.le_of_lt lt)]
  · rw [BitVec.eq_of_toNat_eq eq]
  · simp [gt, Nat.not_lt.mpr (Nat.le_of_lt gt)]

variable {join : Join} {h : Nat}

/-- A perfect subtree with cached digests. -/
inductive Branch (join : Join) : Nat → U256 → Type where
  | leaf (x : U256) : Branch join 0 x
  | fork {h : Nat} {l r : U256} (left : Branch join h l) (right : Branch join h r) :
      Branch join (h+1) (join l r)

structure Perfect (height : Nat) (join : Join := node) where
  root : U256
  tree : Branch join height root

structure Opening (join : Join) (h : Nat) (index root : U256) where
  leaf : U256
  siblings : List U256
  size : siblings.length = h
  sound : rebuild join index 0 leaf siblings = root

/-- A whole-tree proof also certifies that the index names a leaf. -/
structure Inclusion (join : Join) (h : Nat) (index root : U256)
    extends Opening join h index root where
  inside : index.toNat < 2^h

namespace Perfect

def fork (left right : Perfect h join) : Perfect (h+1) join :=
  ⟨_, .fork left.tree right.tree⟩

def tabulate (join : Join) : (height : Nat) → (Fin (2^height) → U256) → Perfect height join
  | 0, f => ⟨_, .leaf (f 0)⟩
  | h+1, f =>
    let l := tabulate join h fun i => f ⟨i, by rw [Nat.pow_succ]; omega⟩
    let r := tabulate join h fun i => f ⟨2^h + i, by rw [Nat.pow_succ]; omega⟩
    fork l r

def ofArray? (height : Nat) (leaves : Array U256) (join : Join := node) :
    Option (Perfect height join) :=
  if size : leaves.size = 2^height then
    some (tabulate join height (fun i => leaves[i.val]'(by rw [size]; exact i.isLt)))
  else none

/-- Only one new node per level. The two children share the same tree. -/
def uniform (value : U256) (join : Join := node) : (h : Nat) → Perfect h join
  | 0 => ⟨_, .leaf value⟩
  | h+1 =>
    let child := uniform value join h
    fork child child

def children (t : Perfect (h+1) join) : Perfect h join × Perfect h join :=
  match t with
  | ⟨_, .fork l r⟩ => (⟨_, l⟩, ⟨_, r⟩)

/-- Replace one leaf, sharing the other path branches. Only the low
`height` bits select the local path in a subtree. -/
def replacePath (index value : U256) : {height : Nat} → Perfect height join → Perfect height join
  | 0, _ => ⟨_, .leaf value⟩
  | h+1, t =>
    let (l, r) := t.children
    if index.getLsbD h then fork l (replacePath index value r) else fork (replacePath index value l) r

def replace (t : Perfect h join) (index value : U256)
    (_inside : index.toNat < 2^h := by decide) : Perfect h join :=
  t.replacePath index value

def replace? (t : Perfect h join) (index value : U256) : Option (Perfect h join) :=
  if inside : index.toNat < 2^h then some (t.replace index value inside) else none

/-- Carry the known upper path down to the leaf. Each sibling is allocated once. -/
def descend (index : U256) : {height : Nat} → Perfect height join →
    List U256 → U256 × List U256
  | 0, t, upper => (t.root, upper)
  | h+1, t, upper =>
    let (l, r) := t.children
    if index.getLsbD h then descend index r (l.root :: upper)
    else descend index l (r.root :: upper)

theorem children_root (t : Perfect (h+1) join) :
    join t.children.1.root t.children.2.root = t.root := by
  obtain ⟨_, tree⟩ := t
  cases tree
  rfl

private theorem descend_ok (t : Perfect h join) (index : U256) (upper : List U256) :
    (t.descend index upper).2.length = h + upper.length ∧
    rebuild join index 0 (t.descend index upper).1 (t.descend index upper).2 =
      rebuild join index h t.root upper := by
  induction h generalizing upper with
  | zero => simp [descend]
  | succ h ih =>
    rw [descend]
    dsimp only
    split
    · next high =>
      obtain ⟨size, ok⟩ := ih t.children.2 (t.children.1.root :: upper)
      rw [rebuild, ordered, ite_eq_left high, t.children_root] at ok
      exact ⟨by rw [size, List.length_cons]; omega, ok⟩
    · next low =>
      obtain ⟨size, ok⟩ := ih t.children.1 (t.children.2.root :: upper)
      rw [rebuild, ordered, ite_eq_right low, t.children_root] at ok
      exact ⟨by rw [size, List.length_cons]; omega, ok⟩

/-- Open a subtree using the low bits of a global index. The enclosing
forest checks the high bits against its size and peak position. -/
def path (t : Perfect h join) (index : U256) : Opening join h index t.root :=
  let opened := t.descend index []
  ⟨opened.1, opened.2, (t.descend_ok index []).1, (t.descend_ok index []).2⟩

def prove (t : Perfect h join) (index : U256) (inside : index.toNat < 2^h := by decide) :
    Inclusion join h index t.root :=
  ⟨t.path index, inside⟩

def prove? (t : Perfect h join) (index : U256) : Option (Inclusion join h index t.root) :=
  if inside : index.toNat < 2^h then some (t.prove index inside) else none

/-- Check a path relative to the whole tree. Reject out-of-range indices. -/
def verify (height : Nat) (index leaf root : U256) (siblings : List U256)
    (join : Join := node) : Bool :=
  siblings.length == height && index.toNat < 2^height &&
    rebuild join index 0 leaf siblings == root

end Perfect


/-- A sorted-pair tree with OpenZeppelin's complete binary heap layout.
Duplicate leaves can use the same proof. Include an index to distinguish
multiple allocations to the same account. -/
structure Binary (join : Join := node) where
  root : U256
  private table : Std.TreeMap U256 (List U256)
  valid : ∀ x xs, table[x]? = some xs → rebuild (sortPair join) 0 0 x xs = root

namespace Binary

private inductive Heap (join : Join) : U256 → Type where
  | leaf (x : U256) : Heap join x
  | fork {a b : U256} (l : Heap join a) (r : Heap join b) : Heap join (sortPair join a b)

private def build (join : Join) (leaves : Array U256) (i : Nat) (inside : i < 2*leaves.size-1) :
    (root : U256) × Heap join root :=
  if child : i < leaves.size-1 then
    let l := build join leaves (2*i+1) (by omega)
    let r := build join leaves (2*i+2) (by omega)
    ⟨_, .fork l.2 r.2⟩
  else ⟨_, .leaf leaves[2*leaves.size-2-i]⟩
termination_by 2*leaves.size-1-i
decreasing_by all_goals omega

private def collect {root : U256} {value : U256} (t : Heap join value)
    (path : List U256) (ok : rebuild (sortPair join) 0 0 value path = root)
    (acc : Binary join) (same : acc.root = root) : {out : Binary join // out.root = root} :=
  match t with
  | .leaf x => ⟨⟨root, acc.table.insert x path, by
      intro y p hp
      rw [Std.TreeMap.getElem?_insert] at hp
      split at hp
      · next eq =>
        have : x = y := Std.LawfulEqCmp.eq_of_compare eq
        subst y
        cases hp
        exact ok
      · exact same ▸ acc.valid y p hp⟩, rfl⟩
  | .fork (a := a) (b := b) l r =>
    let left := collect l (b :: path) (by
      rw [rebuild_zero] at ok ⊢
      exact ok)
      acc same
    collect r (a :: path) (by
      rw [rebuild_zero] at ok ⊢
      rwa [List.foldl_cons, sortPair_comm]) left.val left.property

def ofArray? (leaves : Array U256) (join : Join := node) : Option (Binary join) := do
  let sorted := leaves.qsort (fun a b => a < b)
  if nonempty : 0 < 2*sorted.size-1 then
    let ⟨root, t⟩ := build join sorted 0 nonempty
    return (collect t [] rfl ⟨root, ∅, by simp⟩ rfl).val
  else none

def prove? (t : Binary join) (leaf : U256) : Option (List U256) := t.table[leaf]?

def verify (leaf root : U256) (siblings : List U256) (join : Join := node) : Bool :=
  siblings.foldl (sortPair join) leaf == root

end Binary


/-- An empty sparse subtree is shared across keys. Updates allocate
one branch per bit of the key, including deletion. -/
structure Sparse (height : Height := 256) (join : Join := node) where
  tree : Perfect height.val join

namespace Sparse

structure Proof where
  mask : U256
  siblings : List U256
  deriving Repr, DecidableEq

def entryHash (key value : U256) : U256 :=
  digest ([1] ++ Bytes.ofWord key ++ Bytes.ofWord value)

def empty (height : Height := 256) (join : Join := node) : Sparse height join :=
  ⟨Perfect.uniform 0 join height.val⟩

variable {height : Height}

def root (t : Sparse height join) : U256 := t.tree.root

/-- A key outside the tree is invalid, including for a deletion. -/
def set? (t : Sparse height join) (key : U256) (value : Option U256) : Option (Sparse height join) :=
  (t.tree.replace? key (value.elim 0 (entryHash key))).map Sparse.mk

/-- Entries are applied in order. A later entry replaces an earlier one. -/
def ofList? (entries : List (U256 × U256)) (height : Height := 256) (join : Join := node) :=
  entries.foldlM (fun t (key, x) => t.set? key (some x)) (empty height join)

def compress (join : Join) (vacant : U256) : List U256 → Nat × List U256
  | [] => (0, [])
  | a :: rest =>
    let (bits, hashes) := compress join (join vacant vacant) rest
    if a = vacant then (2*bits, hashes) else (2*bits+1, a :: hashes)

def encode (join : Join) (xs : List U256) : Proof :=
  let (bits, hashes) := compress join 0 xs
  ⟨BitVec.ofNat 256 bits, hashes⟩

def expand (join : Join) (vacant : U256) : Nat → Nat → List U256 → Option (List U256)
  | 0, bits, xs => if bits = 0 ∧ xs = [] then some [] else none
  | h+1, bits, xs => do
    if bits % 2 = 0 then
      return vacant :: (← expand join (join vacant vacant) h (bits / 2) xs)
    let a :: rest := xs | none
    guard (a ≠ vacant)
    return a :: (← expand join (join vacant vacant) h (bits / 2) rest)

def Proof.decode (p : Proof) (height : Height := 256) (join : Join := node) : Option (List U256) :=
  expand join 0 height.val p.mask.toNat p.siblings

/-- One opening serves both membership and absence. -/
def prove? (t : Sparse height join) (key : U256) : Option Proof :=
  (t.tree.prove? key).map fun p => encode join p.siblings

def verifyProof (root : U256) (key : U256) (value : Option U256) (p : Proof)
    (height : Height := 256) (join : Join := node) : Bool :=
  key.toNat < 2^height.val && (p.decode height join).any fun xs =>
    rebuild join key 0 (value.elim 0 (entryHash key)) xs == root

end Sparse


namespace MountainRange

/-- Low peaks come first. Each step doubles the width of a peak. -/
inductive Forest (join : Join) : Nat → Type where
  | empty {h : Nat} : Forest join h
  | skip {h : Nat} (higher : Forest join (h+1)) : Forest join h
  | peak {h : Nat} (tree : Perfect h join) (higher : Forest join (h+1)) : Forest join h

def Forest.units : {h : Nat} → Forest join h → Nat
  | _, .empty => 0
  | _, .skip higher => 2 * higher.units
  | _, .peak _ higher => 2 * higher.units + 1

/-- Binary carry. The older subtree is always the left child. -/
def Forest.push : {h : Nat} → Forest join h → Perfect h join → Forest join h
  | _, .empty, t => .peak t .empty
  | _, .skip higher, t => .peak t higher
  | _, .peak left higher, t => .skip (higher.push (left.fork t))

def Forest.roots : {h : Nat} → Forest join h → List U256
  | _, .empty => []
  | _, .skip higher => higher.roots
  | _, .peak t higher => t.root :: higher.roots

def addPeak (join : Join) (right : Option U256) (peak : U256) :=
  right.elim peak (join peak)

def bag (join : Join) (peaks : List U256) (right : Option U256 := none) : Option U256 :=
  peaks.foldl (fun r p => some (addPeak join r p)) right

def commitment (count : Nat) (root : U256) : U256 :=
  digest ([2] ++ Bytes.ofWord (BitVec.ofNat 256 count) ++ Bytes.ofWord root)

structure Proof where
  leaf : U256
  siblings : List U256
  right : Option U256
  left : List U256
  deriving Repr, DecidableEq

def Forest.openAt (index : U256) :
    {h : Nat} → Forest join h → Nat → Option U256 → Option Proof
  | _, .empty, _, _ => none
  | _, .skip higher, pos, right => higher.openAt index (pos/2) right
  | _, .peak tree higher, pos, right =>
    if pos = 2 * higher.units then
      let p := tree.path index
      some ⟨p.leaf, p.siblings, right, higher.roots⟩
    else higher.openAt index (pos/2) (some (addPeak join right tree.root))

def peakCount (n : Nat) : Nat :=
  if n = 0 then 0 else n % 2 + peakCount (n / 2)
termination_by n
decreasing_by omega

/-- Check that the peak and the number of witnesses agree with the size. -/
def Proof.valid (p : Proof) (count : Nat) (index : U256) : Prop :=
  let h := p.siblings.length
  let above := count / 2^h
  index.toNat < count ∧ count < 2^256 ∧
  index.toNat / 2^h + 1 = above ∧ above % 2 = 1 ∧
  p.right.isSome = decide (count % 2^h ≠ 0) ∧ p.left.length = peakCount (above / 2)

instance (p : Proof) (count : Nat) (index : U256) : Decidable (p.valid count index) := by
  unfold Proof.valid
  infer_instance

def Proof.recover (p : Proof) (count : Nat) (index : U256) (join : Join := node) : U256 :=
  let peak := rebuild join index 0 p.leaf p.siblings
  commitment count (p.left.foldl (fun r l => join l r) (addPeak join p.right peak))

def Proof.verify (p : Proof) (count : Nat) (index root : U256) (join : Join := node) : Bool :=
  decide (p.valid count index) && p.recover count index join == root

end MountainRange

structure MountainRange (join : Join := node) where
  forest : MountainRange.Forest join 0
  fits : forest.units < 2^256

namespace MountainRange

def empty (join : Join := node) : MountainRange join := ⟨.empty, by rw [Forest.units]; decide⟩

def size (t : MountainRange join) := t.forest.units

def append? (t : MountainRange join) (leaf : U256) : Option (MountainRange join) :=
  let forest := t.forest.push ⟨leaf, .leaf leaf⟩
  if fits : forest.units < 2^256 then some ⟨forest, fits⟩ else none

def ofList? (leaves : List U256) (join : Join := node) :=
  leaves.foldlM append? (empty join)

def root? (t : MountainRange join) : Option U256 :=
  (bag join t.forest.roots).map (commitment t.size)

def prove? (t : MountainRange join) (index : U256) : Option Proof :=
  if index.toNat < t.size then t.forest.openAt index index.toNat none else none

end MountainRange

end Omegyu.Std.Merkle
