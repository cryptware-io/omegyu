import Tests.Combinations.Calls

/-! # Dynamic ABI tails across typed calls, event topics and stored trees -/

namespace Tests.Combinations.Values

open Omegyu Omegyu.Check Omegyu.Dsl
open Calls (IQuery service)

structure Page where
  rows : Array (Array Bytes)
  fallback : Vector Bytes 2
  deriving Value

inductive Selection where
  | hit (data : Bytes)
  | miss (choices : Vector Bytes 2)
  deriving Value

structure IIndex where
  lookup (page : Page) (i j : U256) : View Selection
  deriving Interface

def lookup : IIndex.Impl where
  lookup page i j := do
    if i < page.rows.count && j < page.rows[i].count then
      return Selection.Expr.hit page.rows[i][j]
    return Selection.Expr.miss page.fallback

def index : Contract := lookup.module.deployed "Index"

structure IClient where
  fetch (target : Address) (page : Page) (i j k : U256) : View Bytes
  deriving Interface

def clientImpl : IClient.Impl where
  fetch target page i j k := do
    let choice ← (IIndex.Handle.mk target).lookup page i j
    choice.cases { hit := pure, miss := fun choices => pure choices[k] }

def client : Contract := clientImpl.module.deployed "Client"

def ragged : Test := both "ragged and fixed arrays in returned sums" fun share => do
  let net ← Net.new.deploy index alice 131 () (share := share)
  let net ← net.deploy client alice 132 () (share := share)
  let page : Page := ⟨#[#[], #[[], payload 33], #[payload 65]], #v[payload 31, payload 32]⟩
  for (i, j, k, n) in [(1, 0, 2, 0), (1, 1, 9, 33), (2, 0, 10, 65),
      (0, 0, 1, 32), (1, 2, 0, 31), (-1, 0, 1, 32)] do
    let _ ← step net 132 IClient.fetch.sig (131, toVal page, i, j, k, ())
      (encoded .bytes (payload n))
  let _ ← step net 132 IClient.fetch.sig (131, toVal page, 0, 1, 2, ()) (panic 0x32)

inductive Tree where
  | leaf (data : Bytes)
  | fork (left right : Tree)
  deriving Value, Storable

structure Policy where
  tree : AtSlot 5 Tree
  deriving Storage

structure ITree where
  save (tree : Tree) : Call Unit
  total (target : Address) : View U256
  deriving Interface

def stored : ITree.Impl where
  save tree := Policy.store.tree.set tree
  total target := Policy.store.tree.fold {
    leaf := fun data => (IQuery.Handle.mk target).size data
    fork := fun left right => pure (left + right) }

def treeStore : Contract := stored.module.deployed "StoredTree" (layout := .use Policy.layout)

structure IFold where
  flatten (target : Address) (tree : Tree) : View Bytes
  deriving Interface

def folded : IFold.Impl where
  flatten target tree := Tree.Expr.fold tree {
    leaf := fun data => (IQuery.Handle.mk target).copy data
    fork := fun left right => pure (left ++ right) }

def visitor : Contract := folded.module.deployed "Visitor"

def recursive : Test := both "static calls in calldata and storage folds" fun share => do
  let net ← Net.new.deploy service alice 133 () (share := share)
  let net ← net.deploy treeStore alice 134 () (share := share)
  let net ← net.deploy visitor alice 135 () (share := share)
  let a := payload 31
  let b := payload 33
  let c := payload 65
  let tree := Tree.fork (.fork (.leaf a) (.leaf [])) (.fork (.leaf b) (.leaf c))
  let net ← step net 134 ITree.save.sig (toVal tree, ()) (words [])
  let net ← step net 134 ITree.total.sig (133, ()) (words [129])
  let net ← step net 135 IFold.flatten.sig (133, toVal tree, ()) (encoded .bytes (a ++ b ++ c))
  let net ← step net 134 ITree.save.sig (toVal (Tree.leaf a), ()) (words [])
  let _ ← step net 134 ITree.total.sig (133, ()) (words [31])

structure Journal where
  blobs : Bytes → Bytes
  deriving Storage

inductive Event where
  | Changed (key : Indexed Bytes) (old fresh : Bytes)
  deriving Events

structure IJournal where
  replace (key value : Bytes) (abort : Bool) : Call Bytes
  read (key : Bytes) : View Bytes
  deriving Interface

def journalImpl : IJournal.Impl where
  replace key value abort := do
    let old ← Journal.store.blobs[key].load
    Journal.store.blobs[key] ≔ value
    Event.emit (.Changed key old value)
    if abort then panicWith 0x01
    return old
  read key := Journal.store.blobs[key].load

def journal : Contract := journalImpl.module.deployed "Journal" (layout := .use Journal.layout)

def changes : Test := both "dynamic mapping keys and indexed event data" fun share => do
  let net ← Net.new.deploy journal alice 136 () (share := share)
  let key := payload 33
  let mut current := net
  let mut previous : Bytes := []
  for n in [1, 31, 32, 33, 129, 0, 65, 3] do
    let value := payload n
    let count := current.world.logs.size
    let next ← step current 136 IJournal.replace.sig (key, value, false, ())
      (encoded .bytes previous)
    let some log := next.world.logs[count]? | throw "missing change event"
    expect "indexed key" (log.topics.drop 1) [U256.ofBytes (Keccak.hash ⟨key.toArray⟩)]
    expect "both event tails" log.data
      (wordBytes (Values.encode [.bytes, .bytes] (previous, value, ())))
    let next ← step next 136 IJournal.replace.sig (key, previous, true, ()) (panic 0x01)
    expect "no log after rollback" next.world.logs.size (count + 1)
    let next ← step next 136 IJournal.read.sig (key, ()) (encoded .bytes value)
    current ← step next 136 IJournal.read.sig (payload 32, ()) (encoded .bytes [])
    previous := value

def tests : List Test := [ragged, recursive, changes]

end Tests.Combinations.Values
