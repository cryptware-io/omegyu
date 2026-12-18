import Omegyu.Lang.Ty

/-!
# Values on the wire

How Solidity's ABI lays out values, as words.  A tuple is a head and a
tail.  A static component is its words in the head.  A dynamic one is, in
the head, the offset in bytes from the start of the tuple to its own
encoding, which is in the tail: a byte string its length and its bytes, a
tuple with a dynamic component a tuple again, an array its length and its
values as a tuple that starts after it, and a fixed array of dynamic
values its values as a tuple, without a length.  A tuple or fixed array
of static values is static, its members' words in place.  The tails follow
the head in the order of the components, with nothing between them.

A sum is the tuple of its tag and its alternatives, those it does not hold
at their zeros: Solidity's `enum` when no alternative has words, and a
struct `(uint8 tag, …)` of the alternatives with words otherwise.  The tag
is a `uint8` up to 256 alternatives, as Solidity's enum is, and the
fewest whole bytes that hold its last index past them (`Ty.tagName`).

That last sentence is the ABI's strict mode, and it is the only encoding
read here: `Values.decode` reads words by following the offsets, then
accepts them only if they start with the encoding of what it read.  So the
words of a value are unique, a contract's reading of its call data is one
function of the bytes, and what Solidity, and every encoder that follows
the specification, produces is accepted.  Solidity's own decoder accepts
more: tails in any order, overlapping, with unused bytes between them.
Those are refused here.
-/

namespace Omegyu

/-- A byte string read from among `limit` words: empty when its length
word says it has more bytes than those words hold.  No encoding in those
words has such a length, and reading then costs no more than the words
there are, whatever the length word says. -/
def Bytes.within (limit : Nat) (f : Nat → U256) (i : Nat) : List UInt8 :=
  if (f i).toNat ≤ 32 * limit then Bytes.read f i else []

/-- The offsets, in bytes from the start, of encodings laid out one after
the other from `tail` words on. -/
def Abi.offsets : List (List U256) → (tail : Nat) → List U256
  | [], _ => []
  | member :: members, tail =>
    BitVec.ofNat 256 (32 * tail) :: offsets members (tail + member.length)

/-- The encodings of the values of an array, laid out as a tuple's: when
they are dynamic, the offset of each, then the encodings; when static, the
encodings alone. -/
def Abi.sequence (dynamic : Bool) (members : List (List U256)) : List U256 :=
  if dynamic then Abi.offsets members members.length ++ members.flatten else members.flatten

/-- The words a component takes in the head of a tuple. -/
def Ty.headSize (τ : Ty) : Nat := if τ.dynamic then 1 else τ.size

/-- The number of words of a tuple's head. -/
def Values.headSize (τs : List Ty) : Nat := (τs.map Ty.headSize).sum

mutual
/-- The ABI's encoding of a value: its words when it is static, what its
offset points to when it is dynamic.  A tuple is its head and its tail, a
fixed array the tuple of its values. -/
def Ty.abi : (τ : Ty) → τ.denote → List U256
  | .tuple τs _, vs => Values.heads τs vs (Values.headSize τs) ++ Values.tails τs vs
  | .uint n, v => (Ty.uint n).encode v
  | .int n, v => (Ty.int n).encode v
  | .wide k, v => (Ty.wide k).encode v
  | .address, v => Ty.address.encode v
  | .bool, v => Ty.bool.encode v
  | .fixed n, v => (Ty.fixed n).encode v
  | .bytes, v => Ty.bytes.encode v
  | .string, v => Ty.string.encode v
  | .array a, vs => BitVec.ofNat 256 vs.length :: Abi.sequence a.dynamic (vs.map a.abi)
  | .vector a _ _, vs => Abi.sequence a.dynamic (vs.1.map a.abi)
  | .sum τs _ _, v =>
    let tag := Ty.tagWords τs.length
    let vs := Choice.spread τs v
    Limbs.ofNat tag (Choice.index τs v) ++ Values.heads τs vs (tag + Values.headSize τs)
      ++ Values.tails τs vs
/-- The head of a tuple whose tail starts `tail` words after its start. -/
def Values.heads : (τs : List Ty) → Values τs → (tail : Nat) → List U256
  | [], _, _ => []
  | τ :: τs, (x, xs), tail =>
    if τ.dynamic then BitVec.ofNat 256 (32 * tail) :: Values.heads τs xs (tail + (τ.abi x).length)
    else τ.abi x ++ Values.heads τs xs tail
/-- The tail of a tuple. -/
def Values.tails : (τs : List Ty) → Values τs → List U256
  | [], _ => []
  | τ :: τs, (x, xs) => if τ.dynamic then τ.abi x ++ Values.tails τs xs else Values.tails τs xs
end

mutual
/-- The value of a component, read by following offsets: `head` is the
index of its word in the head of its tuple, which starts at `base`, and
there are `limit` words.  A dynamic tuple or fixed array is a tuple that
starts where its offset points. -/
def Ty.abiAt : (τ : Ty) → (limit : Nat) → (Nat → U256) → (base head : Nat) → τ.denote
  | .tuple τs _, limit, f, base, head =>
    if Values.dynamic τs then
      let inner := base + (f head).toNat / 32
      Values.abiAt τs limit f inner inner
    else Values.abiAt τs limit f base head
  | .uint n, _, f, _, head => (Ty.uint n).decodeAt f head
  | .int n, _, f, _, head => (Ty.int n).decodeAt f head
  | .wide k, _, f, _, head => (Ty.wide k).decodeAt f head
  | .address, _, f, _, head => Ty.address.decodeAt f head
  | .bool, _, f, _, head => Ty.bool.decodeAt f head
  | .fixed n, _, f, _, head => (Ty.fixed n).decodeAt f head
  | .bytes, limit, f, base, head => Bytes.within limit f (base + (f head).toNat / 32)
  | .string, limit, f, base, head => Bytes.within limit f (base + (f head).toNat / 32)
  | .array a, limit, f, base, head =>
    -- The values are a tuple that starts after the length word.  As for a
    -- byte string, a length of more values than there are words reads none.
    let start := base + (f head).toNat / 32
    if (f start).toNat ≤ limit then
      (List.range (f start).toNat).map fun k =>
        a.abiAt limit f (start + 1) (start + 1 + k * a.headSize)
    else []
  | .vector a n _, limit, f, base, head =>
    if a.dynamic then
      let inner := base + (f head).toNat / 32
      ⟨(List.range n).map fun k => a.abiAt limit f inner (inner + k), by simp⟩
    else ⟨(List.range n).map fun k => a.abiAt limit f base (head + k * a.size), by simp⟩
  | .sum τs _ _, limit, f, base, head =>
    let tag := Ty.tagWords τs.length
    if Values.dynamic τs then
      let inner := base + (f head).toNat / 32
      Choice.gather τs (Limbs.toNat tag f inner) (Values.abiAt τs limit f inner (inner + tag))
    else Choice.gather τs (Limbs.toNat tag f head) (Values.abiAt τs limit f base (head + tag))
/-- The values of a tuple that starts at `base`, read by following offsets
from the word `head` of its head on, among `limit` words. -/
def Values.abiAt : (τs : List Ty) → (limit : Nat) → (Nat → U256) → (base head : Nat) →
    Values τs
  | [], _, _, _, _ => ()
  | τ :: τs, limit, f, base, head =>
    (τ.abiAt limit f base head, Values.abiAt τs limit f base (head + τ.headSize))
end

namespace Values

/-- The ABI's encoding of some values as a tuple. -/
def encode (τs : List Ty) (vs : Values τs) : List U256 :=
  heads τs vs (headSize τs) ++ tails τs vs

/-- The values that some words are read as by following offsets. -/
def ofWords (τs : List Ty) (ws : List U256) : Values τs :=
  abiAt τs ws.length (fun i => ws.getD i 0) 0 0

/-- The values some words start with the encoding of, if any. -/
def decode (τs : List Ty) (ws : List U256) : Option (Values τs) :=
  let vs := ofWords τs ws
  let words := encode τs vs
  if ws.take words.length = words then some vs else none

end Values
end Omegyu
