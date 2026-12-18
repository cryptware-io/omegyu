import Tests.Execution.Signed

/-!
# Ethereum test commitments

Build trie nodes directly from distinct keys. World keys are hashed.
Transaction, receipt and withdrawal keys are the RLP of their position.
-/

namespace Tests.Execution

open Omegyu Evm

namespace Trie

abbrev Entry := List Nat × ByteArray

private def path (key : ByteArray) : List Nat :=
  key.data.toList.flatMap fun b => [b.toNat / 16, b.toNat % 16]

private def pack : List Nat → List UInt8
  | hi :: lo :: rest => UInt8.ofNat (16 * hi + lo) :: pack rest
  | _ => []

private def compact (leaf : Bool) (ns : List Nat) : Rlp :=
  let flag := if leaf then 2 else 0
  .bytes (pack (if ns.length % 2 = 0 then flag :: 0 :: ns else (flag + 1) :: ns))

private def shared : List Nat → List Nat → List Nat
  | a :: xs, b :: ys => if a == b then a :: shared xs ys else []
  | _, _ => []

private def reference (node : Rlp) : Read Rlp := do
  let wire ← encode node
  return if wire.size < 32 then node else .binary (Keccak.hash wire)

/-- Keep the input entries at each branch. Deleting a final sibling can
collapse it into a leaf or extension. Rebuilding just that subtree also
handles paths diverging inside a compressed extension. -/
private inductive Tree where
  | node (raw : Rlp) (entries : List Entry) (children : Array (Tree × Rlp))

private def Tree.raw : Tree → Rlp
  | .node r .. => r

private def build : Nat → List Entry → Read Tree
  | _, [] => return .node (.bytes []) [] #[]
  | _, entries@([(ns, value)]) => return .node (.list [compact true ns, .binary value]) entries #[]
  | 0, _ => throw "trie keys collide"
  | fuel + 1, entries@((head, _) :: rest) => do
    let common := rest.foldl (fun p x => shared p x.1) head
    if !common.isEmpty then
      let below := entries.map fun (key, value) => (key.drop common.length, value)
      let child ← build fuel below
      return .node (.list [compact false common, ← reference child.raw]) entries #[]
    let mut children := Array.replicate 16 ([] : List Entry)
    let mut terminal := none
    for (key, value) in entries do
      match key with
      | [] =>
        if terminal.isSome then throw "trie keys collide"
        terminal := some value
      | n :: ns => children := children.modify n ((ns, value) :: ·)
    let mut nodes := #[]
    for child in children do
      let tree ← build fuel child
      nodes := nodes.push (tree, ← reference tree.raw)
    let fields := nodes.toList.map Prod.snd ++ [.binary (terminal.getD .empty)]
    return .node (.list fields) entries nodes

private def fromEntries (entries : List Entry) : Read Tree :=
  build (entries.foldl (fun n e => max n e.1.length) 0) entries

private def rootHash (entries : List Entry) : Read ByteArray := do
  return Keccak.hash (← encode (← fromEntries entries).raw)

def ordered (values : Array ByteArray) : Read ByteArray := do
  let mut entries := []
  for i in [:values.size] do
    entries := (path (← encode (.uint i)), values[i]!) :: entries
  rootHash entries

private def storage (a : Account) : Read ByteArray := do
  let mut entries := []
  for (key, value) in a.storage do
    if value != 0 then
      entries := (path (Keccak.hash key.toBytes), ← encode (.uint value.toNat)) :: entries
  rootHash entries

/-- The interpreter models a zero transfer with an explicit empty account.
The consensus trie omits those accounts and zero-valued slots. -/
private def account (a : Account) : Read (Option ByteArray) := do
  if a.nonce == 0 && a.balance == 0 && a.code.isEmpty then return none
  return some (← encode (.list [.uint a.nonce.toNat, .uint a.balance.toNat,
    .binary (← storage a), .binary (Keccak.hash a.code)]))

private def entriesOf (w : World) : Read (List Entry) := do
  let mut entries := []
  for (address, a) in w.accounts do
    if let some value ← account a then
      entries := (path (Keccak.hash (addrBytes address)), value) :: entries
  return entries

def state (w : World) : Read ByteArray := do rootHash (← entriesOf w)

private abbrev Change := List Nat × Option ByteArray

private def replaceEntries (entries : List Entry) (changes : List Change) : Read Rlp := do
  let mut updated := entries
  for (key, value) in changes do
    updated := updated.filter fun e => e.1 != key
    if let some v := value then updated := (key, v) :: updated
  return (← fromEntries updated).raw

/-- State keys are 64 nibbles. Any branch with at least two nonempty
children remains a branch, with the same references for unmodified paths. -/
private def update : Nat → Tree → List Change → Read Rlp
  | _, tree, [] => pure tree.raw
  | 0, .node _ entries _, changes => replaceEntries entries changes
  | fuel + 1, .node _ entries children, changes => do
    if children.isEmpty then return ← replaceEntries entries changes
    let mut groups := Array.replicate 16 ([] : List Change)
    for (key, value) in changes do
      let i :: rest := key | throw "unexpected short state key"
      groups := groups.modify i ((rest, value) :: ·)
    let mut fields := #[]
    let mut occupied := 0
    for (child, ref) in children, group in groups do
      let x ← if group.isEmpty then pure ref else reference (← update fuel child group)
      if x != .bytes [] then occupied := occupied + 1
      fields := fields.push x
    if occupied < 2 then return ← replaceEntries entries changes
    return .list (fields.push (.bytes [])).toList

/-- Sharing an immutable account is sufficient to avoid reading its
storage. The equality proof is required by Lean's pointer shortcut. -/
private def same (a b : Account) : Bool :=
  withPtrEq a b (fun _ => a.nonce == b.nonce && a.balance == b.balance &&
    a.code == b.code && a.storage.toList == b.storage.toList) (by rintro rfl; simp)

/-- A snapshot is built from the supplied allocation once. Compute edits
from the actual before and after maps, including unexpected changes. No
fixture-supplied diff determines which accounts to check. -/
structure Snapshot where
  private mk ::
  private base : Array (Address × Account)
  private tree : Tree
  root : ByteArray

def snapshot (w : World) : Read Snapshot := do
  let tree ← fromEntries (← entriesOf w)
  return ⟨w.accounts.toArray, tree, Keccak.hash (← encode tree.raw)⟩

def Snapshot.state (s : Snapshot) (w : World) : Read ByteArray := do
  let mut edits := []
  let mut i := 0
  for (address, a) in w.accounts do
    for k in [i:s.base.size] do
      let (old, _) := s.base[k]!
      if old ≥ address then break
      edits := (path (Keccak.hash (addrBytes old)), none) :: edits
      i := i + 1
    if let some (old, prev) := s.base[i]? then
      if old == address then
        i := i + 1
        if same prev a then continue
    edits := (path (Keccak.hash (addrBytes address)), ← account a) :: edits
  for k in [i:s.base.size] do
    edits := (path (Keccak.hash (addrBytes s.base[k]!.1)), none) :: edits
  if edits.isEmpty then return s.root
  return Keccak.hash (← encode (← update 64 s.tree edits))

end Trie

def logList (logs : Array Log) : Rlp :=
  .list (logs.toList.map fun l => .list [.binary (addrBytes l.address),
    .list (l.topics.map fun word => .binary word.toBytes), .binary l.data])

private def accrue (bloom : Nat) (input : ByteArray) : Nat := Id.run do
  let hash := Keccak.hash input
  let mut bits := bloom
  for i in [0, 2, 4] do
    let offset := (256 * hash[i]!.toNat + hash[i+1]!.toNat) % 2048
    bits := bits ||| (1 <<< offset)
  return bits

def bloom (logs : Array Log) : ByteArray := Id.run do
  let mut bits := 0
  for entry in logs do
    bits := accrue bits (addrBytes entry.address)
    for topic in entry.topics do bits := accrue bits topic.toBytes
  let mut bs := ByteArray.emptyWithCapacity 256
  for i in [:256] do bs := bs.push (bits >>> (8 * (255 - i))).toUInt8
  return bs

structure Result where
  kind : Nat
  gas : Nat
  blob : Nat
  hashes : List U256
  success : Bool
  after : World

def Result.receipt (r : Result) (previous : Nat) : Read ByteArray := do
  let logs := r.after.logs
  return Signed.tagged r.kind (← encode (.list [.uint (if r.success then 1 else 0),
    .uint (previous + r.gas), .binary (bloom logs), logList logs]))

end Tests.Execution
