import Omegyu.Check
import Tests.Abi

/-!
# Values of every type kept whole, and keys of every type

A contract keeps values with byte strings and arrays inside them whole:
a struct of a string, arrays and a number, a sum whose alternatives hold
arrays, an array of arrays.  It keys mappings with values of the same
kinds.  Compiled code and its intermediate code are run against the meaning
call by call, with shorter values written over longer ones and keys that
differ by a word, a length or a count only.  The slots are those
`Ty.trace` gives; `Tests/Layout.lean` reads them.
-/

namespace Tests.Stored

open Omegyu Omegyu.Dsl Omegyu.Check
open Tests.Abi (reply utf8)

/-- A record with byte strings and arrays among its members. -/
structure Profile where
  name : String
  scores : Array U256
  tags : Array String
  level : U256
  deriving Value

/-- A sum whose alternatives hold arrays. -/
inductive Batch where
  | empty
  | many (xs : Array U256)
  | named (label : String) (rows : Array (Array U256))
  deriving Value

/-- An array of arrays. -/
abbrev Grid : Ty := .array (.array .u256)

/-- Values kept whole, and mappings keyed by values with dynamic parts. -/
structure State where
  profile : Profile
  batch : Batch
  grid : Val Grid
  byName : String → U256
  byList : Val (.array .u256) → U256
  byProfile : Profile → U256
  byBatch : Batch → U256
  units : Val (.array .unit)
  byUnits : Val (.array .unit) → U256
  deriving Storable

def state : StoreOf State := Store.root _

example : Action [] U256 := do
  let profile ← state.profile.load
  return profile.level

namespace Method

def setProfile : Method .unit := .procedure "setProfile" [Profile] fun p => do state.profile ≔ p
def profile : Method .unit := .view "profile" [] Profile state.profile.load
def setBatch : Method .unit := .procedure "setBatch" [Batch] fun b => do state.batch ≔ b
def batch : Method .unit := .view "batch" [] Batch state.batch.load
def setGrid : Method .unit := .procedure "setGrid" [Grid] fun g => do state.grid ≔ g
def grid : Method .unit := .view "grid" [] Grid state.grid.load
def putName : Method .unit :=
  .procedure "putName" [.string, .u256] fun k v => do state.byName[k] ≔ v
def ofName : Method .unit := .view "ofName" [.string] .u256 fun k => state.byName[k].load
def putList : Method .unit :=
  .procedure "putList" [.array .u256, .u256] fun k v => do state.byList[k] ≔ v
def ofList : Method .unit := .view "ofList" [.array .u256] .u256 fun k => state.byList[k].load
def putProfile : Method .unit :=
  .procedure "putProfile" [Profile, .u256] fun k v => do state.byProfile[k] ≔ v
def ofProfile : Method .unit := .view "ofProfile" [Profile] .u256 fun k => state.byProfile[k].load
def putBatch : Method .unit :=
  .procedure "putBatch" [Batch, .u256] fun k v => do state.byBatch[k] ≔ v
def ofBatch : Method .unit := .view "ofBatch" [Batch] .u256 fun k => state.byBatch[k].load
/-- An array of values of no words: kept, keyed, compared and passed back. -/
def setUnits : Method .unit :=
  .procedure "setUnits" [.array .unit, .u256] fun xs v => do
    state.units ≔ xs
    state.byUnits[xs] ≔ v
def units : Method .unit := .view "units" [] (.array .unit) state.units.load
def ofUnits : Method .unit := .view "ofUnits" [.array .unit] .u256 fun k => state.byUnits[k].load
def sameUnits : Method .unit :=
  .returning "sameUnits" [.array .unit, .array .unit] .bool fun xs ys => pure (Expr.eq xs ys)
def threeUnits : Method .unit :=
  .returning "threeUnits" [] (.array .unit) (pure (.const [(), (), ()]))

end Method

def contract : Contract :=
  (Module.ofMethods
      [ Method.setProfile, Method.profile, Method.setBatch, Method.batch, Method.setGrid,
        Method.grid, Method.putName, Method.ofName, Method.putList, Method.ofList,
        Method.putProfile, Method.ofProfile, Method.putBatch, Method.ofBatch, Method.setUnits,
        Method.units, Method.ofUnits, Method.sameUnits, Method.threeUnits ]).deployed
    "Stored"

/-- A string of more than 32 bytes. -/
def long : String := "a name of more than thirty-two bytes, to take two words"

def profile (name : String) (scores : List U256) (tags : List String) (level : U256) :
    (Ty.of Profile).denote :=
  toVal (Profile.mk name scores.toArray tags.toArray level)

def batch (b : Batch) : (Ty.of Batch).denote := toVal b

/-- A call of a method with its arguments, and how it is expected to end. -/
def ask (what : String) (m : Method .unit) (args : Values m.params) (ended : Ended) :
    String × Sig × List U256 × Ended :=
  (what, m.sig, Values.encode m.params args, ended)

/-- Sends the calls in turn, each expected to end as given, on every side. -/
def steps (net : Net) : List (String × Sig × List U256 × Ended) → Except String Net
  | [] => pure net
  | (what, sig, args, expected) :: rest => do
    let (net, ended) ← net.send 0xa11ce 0x5d sig args
    expect what ended expected
    steps net rest

def done : Ended := reply .unit ()

def kept : Test :=
  { name := "stored: values with strings and arrays inside, kept whole, read back as the meaning"
    check := do
      let net ← Net.new.deploy contract 0xa11ce 0x5d ()
      let full := profile long [1, 2, 3] ["x", long] 7
      let rows : Batch := .named long #[#[1, 2], #[], #[3]]
      let _ ← steps net
        [ ask "nothing kept" Method.profile () (reply Profile (profile "" [] [] 0)),
          ask "a profile" Method.setProfile (full, ()) done,
          ask "read back" Method.profile () (reply Profile full),
          ask "a shorter one over it" Method.setProfile (profile "b" [9] [] 8, ()) done,
          ask "read back, nothing of the longer" Method.profile ()
            (reply Profile (profile "b" [9] [] 8)),
          ask "empty strings in an array" Method.setProfile (profile "" [] ["", ""] 0, ()) done,
          ask "read back, empty" Method.profile () (reply Profile (profile "" [] ["", ""] 0)),
          ask "no batch" Method.batch () (reply Batch (batch .empty)),
          ask "a batch of words" Method.setBatch (batch (.many #[1, 2]), ()) done,
          ask "read back" Method.batch () (reply Batch (batch (.many #[1, 2]))),
          ask "rows over it" Method.setBatch (batch rows, ()) done,
          ask "the rows" Method.batch () (reply Batch (batch rows)),
          ask "no batch over them" Method.setBatch (batch .empty, ()) done,
          ask "none" Method.batch () (reply Batch (batch .empty)),
          ask "an empty grid" Method.grid () (reply Grid []),
          ask "a grid" Method.setGrid ([[1, 2, 3], [], [4]], ()) done,
          ask "read back" Method.grid () (reply Grid [[1, 2, 3], [], [4]]),
          ask "a smaller one" Method.setGrid ([[5]], ()) done,
          ask "read back" Method.grid () (reply Grid [[5]]) ] }

def keyed : Test :=
  { name := "stored: mappings keyed by strings, arrays, structs and sums, as the meaning"
    check := do
      let net ← Net.new.deploy contract 0xa11ce 0x5d ()
      let p := profile "p" [1] [long] 2
      let rows : Batch := .named "x" #[#[1]]
      let _ ← steps net
        [ ask "a short name" Method.putName (utf8 "alice", 1, ()) done,
          ask "a long one" Method.putName (utf8 long, 2, ()) done,
          ask "the short" Method.ofName (utf8 "alice", ()) (reply .u256 1),
          ask "the long" Method.ofName (utf8 long, ()) (reply .u256 2),
          ask "a prefix" Method.ofName (utf8 "alic", ()) (reply .u256 0),
          ask "the empty name" Method.ofName ([], ()) (reply .u256 0),
          ask "kept under it" Method.putName ([], 3, ()) done,
          ask "read" Method.ofName ([], ()) (reply .u256 3),
          ask "a list" Method.putList ([1, 2], 5, ()) done,
          ask "read" Method.ofList ([1, 2], ()) (reply .u256 5),
          ask "a shorter list" Method.ofList ([1], ()) (reply .u256 0),
          ask "a zero after" Method.ofList ([1, 2, 0], ()) (reply .u256 0),
          ask "the empty list" Method.ofList ([], ()) (reply .u256 0),
          ask "kept under it" Method.putList ([], 6, ()) done,
          ask "read" Method.ofList ([], ()) (reply .u256 6),
          ask "a profile" Method.putProfile (p, 7, ()) done,
          ask "read" Method.ofProfile (p, ()) (reply .u256 7),
          ask "another level" Method.ofProfile (profile "p" [1] [long] 3, ()) (reply .u256 0),
          ask "a tag moved" Method.ofProfile (profile "p" [1, 0] [long] 2, ()) (reply .u256 0),
          ask "rows" Method.putBatch (batch rows, 8, ()) done,
          ask "read" Method.ofBatch (batch rows, ()) (reply .u256 8),
          ask "one more row" Method.ofBatch (batch (.named "x" #[#[1], #[]]), ())
            (reply .u256 0),
          ask "another alternative" Method.ofBatch (batch (.many #[1]), ()) (reply .u256 0) ] }

/-- Units as the language's values. -/
def units (n : Nat) : (Ty.array .unit).denote := List.replicate n ()

/-- The words of a call to `setUnits` with a count, which need not be that
of the values the call data holds. -/
def setUnitsWords (count : Nat) (rest : List U256) : List U256 :=
  [0x40, 1, BitVec.ofNat 256 count] ++ rest

def noWords : Test :=
  { name := "stored: arrays of values of no words, counted only, as the meaning"
    check := do
      let net ← Net.new.deploy contract 0xa11ce 0x5d ()
      -- A count in call data is at most the words after the selector.
      let net ← steps net
        [ ask "none kept" Method.units () (reply (.array .unit) (units 0)),
          ask "two" Method.setUnits (units 2, 7, ()) done,
          ask "read back" Method.units () (reply (.array .unit) (units 2)),
          ask "keyed by their count" Method.ofUnits (units 2, ()) (reply .u256 7),
          ask "not by another" Method.ofUnits (units 1, ()) (reply .u256 0),
          ask "more than the words" Method.ofUnits (units 3, ()) (.reverted .empty),
          ask "equal counts" Method.sameUnits (units 2, units 2, ()) (reply .bool true),
          ask "other counts" Method.sameUnits (units 2, units 3, ()) (reply .bool false),
          ask "a constant" Method.threeUnits () (reply (.array .unit) (units 3)) ]
      -- The count is at most the words of the call data after the
      -- selector: here three.
      let (net, ended) ← net.send 0xa11ce 0x5d Method.setUnits.sig (setUnitsWords 3 [])
      expect "as many as the words" ended done
      let (_, ended) ← net.send 0xa11ce 0x5d Method.setUnits.sig (setUnitsWords 4 [])
      expect "one more" ended (.reverted .empty) }

/-! ## Sums of no alternatives and of more than 256 -/

/-- A structure of no fields: the tuple of none. -/
structure Nothing where
  deriving Value

/-- A sum of 300 alternatives, the last of a word: its tag is a `uint16`. -/
abbrev Many : Ty := .sum (List.replicate 299 .unit ++ [.u256])

/-- An enum of 300 alternatives. -/
abbrev Enum : Ty := .sum (List.replicate 300 .unit)

/-- A sum of no alternatives, with one value, its tag 0. -/
abbrev Never : Ty := .sum []

set_option maxRecDepth 4000 in
/-- Values of the sums kept, and keys of them. -/
structure Edges where
  many : Val Many
  byMany : Val Many → U256
  never : Val Never
  deriving Storable

def edges : StoreOf Edges := Store.root _

namespace Edge

def echoMany : Method .unit := .returning "echoMany" [Many] Many pure
def echoEnum : Method .unit := .returning "echoEnum" [Enum] Enum pure
def echoNever : Method .unit := .returning "echoNever" [Never] Never pure
def echoNothing : Method .unit := .returning "echoNothing" [Nothing] Nothing pure
def keep : Method .unit :=
  .procedure "keep" [Many, Never, .u256] fun m n v => do
    edges.many ≔ m
    edges.never ≔ n
    edges.byMany[m] ≔ v
def many : Method .unit := .view "many" [] Many edges.many.load
def never : Method .unit := .view "never" [] Never edges.never.load
def ofMany : Method .unit := .view "ofMany" [Many] .u256 fun m => edges.byMany[m].load

end Edge

def edgesContract : Contract :=
  (Module.ofMethods
      [ Edge.echoMany, Edge.echoEnum, Edge.echoNever, Edge.echoNothing, Edge.keep, Edge.many,
        Edge.never, Edge.ofMany ]).deployed
    "Edges"

/-- The value of `Many` its words hold. -/
def many (tag x : U256) : Many.denote := Ty.decode Many [tag, x]

def sumEdges : Test :=
  { name := "stored: sums of no alternatives and of 300, a structure of no fields, as the meaning"
    check := do
      expect "the tag of 300 alternatives" Many.abiName "(uint16,uint256)"
      expect "an enum of 300" Enum.abiName "uint16"
      expect "the tag of none" Never.abiName "uint8"
      expect "no fields" (Ty.of Nothing).abiName "()"
      let net ← Net.new.deploy edgesContract 0xa11ce 0x5d ()
      let words (what : String) (sig : Sig) (ws : List U256) (ended : Ended) :=
        (what, sig, ws, ended)
      let echoed (ws : List U256) : Ended := .returned (wordBytes ws)
      let _ ← steps net
        [ words "the last alternative" Edge.echoMany.sig [299, 5] (echoed [299, 5]),
          words "one without words, at its zero" Edge.echoMany.sig [256, 0] (echoed [256, 0]),
          words "one without words, not at its zero" Edge.echoMany.sig [256, 1]
            (.reverted .empty),
          words "past the last" Edge.echoMany.sig [300, 0] (.reverted .empty),
          words "the last of the enum" Edge.echoEnum.sig [299] (echoed [299]),
          words "past it" Edge.echoEnum.sig [300] (.reverted .empty),
          words "the one value" Edge.echoNever.sig [0] (echoed [0]),
          words "no other" Edge.echoNever.sig [1] (.reverted .empty),
          words "nothing" Edge.echoNothing.sig [] (echoed []),
          ask "kept" Edge.keep (many 299 5, Ty.decode Never [0], 9, ()) done,
          ask "read back" Edge.many () (reply Many (many 299 5)),
          ask "the one value" Edge.never () (reply Never (Ty.decode Never [0])),
          ask "keyed" Edge.ofMany (many 299 5, ()) (reply .u256 9),
          ask "not by another alternative" Edge.ofMany (many 256 0, ()) (reply .u256 0) ] }

/-! ## A structure of four words, kept by field and kept whole

`python3 scripts/gas.py` measures what a write of one field and of all four costs
when the structure derives `Storable`, each field a place, and when it
derives `Value` and is kept whole. -/

/-- An order whose fields are places of their own. -/
structure Order where
  price : U256
  amount : U256
  owner : Address
  time : U256
  deriving Storable

/-- The same fields as one value. -/
structure Quote where
  price : U256
  amount : U256
  owner : Address
  time : U256
  deriving Value

structure Book where
  orders : U256 → Order
  quotes : U256 → Quote
  deriving Storable

def book : StoreOf Book := Store.root _

namespace Books

def setPrice : Method .unit :=
  .procedure "setPrice" [.u256, .u256] fun i x => do book.orders[i].price ≔ x
def setOrder : Method .unit :=
  .procedure "setOrder" [.u256, Quote] fun i (q : Quote.Expr _) => do
    book.orders[i].price ≔ q.price
    book.orders[i].amount ≔ q.amount
    book.orders[i].owner ≔ q.owner
    book.orders[i].time ≔ q.time
def price : Method .unit := .view "price" [.u256] .u256 fun i => book.orders[i].price.load
def setQuote : Method .unit :=
  .procedure "setQuote" [.u256, Quote] fun i q => do book.quotes[i] ≔ q
def setQuotePrice : Method .unit :=
  .procedure "setQuotePrice" [.u256, .u256] fun i x => do
    let q ← book.quotes[i].load
    book.quotes[i] ≔ q.withPrice x
def quotePrice : Method .unit :=
  .view "quotePrice" [.u256] .u256 fun i => do
    let q ← book.quotes[i].load
    pure q.price

end Books

def books : Contract :=
  (Module.ofMethods
      [ Books.setPrice, Books.setOrder, Books.price, Books.setQuote, Books.setQuotePrice,
        Books.quotePrice ]).deployed
    "Books"

def quote (price amount : U256) (owner : Address) (time : U256) : (Ty.of Quote).denote :=
  toVal (Quote.mk price amount owner time)

def byField : Test :=
  { name := "stored: a structure kept by field and one kept whole, as the meaning"
    check := do
      let net ← Net.new.deploy books 0xa11ce 0x5d ()
      let _ ← steps net
        [ ask "an order" Books.setOrder (3, quote 5 6 0xb0b 7, ()) done,
          ask "its price" Books.price (3, ()) (reply .u256 5),
          ask "a price alone" Books.setPrice (3, 9, ()) done,
          ask "the new price" Books.price (3, ()) (reply .u256 9),
          ask "a quote" Books.setQuote (3, quote 5 6 0xb0b 7, ()) done,
          ask "its price" Books.quotePrice (3, ()) (reply .u256 5),
          ask "a price alone" Books.setQuotePrice (3, 9, ()) done,
          ask "the new price" Books.quotePrice (3, ()) (reply .u256 9) ] }

namespace Pages

abbrev Entry : Ty := .sum [.string, .array .u256]
abbrev Page : Ty := .tuple [.u256, .array (.vector Entry 2), .bytes]

structure Book where
  page : Val Page
  deriving Storable

def current : StoreOf Book := Store.root _
def draft : StoreOf Book := Store.root _ .transient

/-- One frame stages a page. A later frame in this transaction may publish it. -/
def stage : Method .unit := .procedure "stage" [Page] fun page => do draft.page ≔ page

/-- Publishing consumes the draft and returns the newly installed page. -/
def publish : Method .unit := .returning "publish" [] Page do
  current.page ≔ (← draft.page.load)
  draft.page ≔ .const Page.zero
  current.page.load

def contract : Contract :=
  (Module.ofMethods [stage, publish]).deployed "Book"

def kept : Test :=
  { name := "stored: nested arrays of sums in both storage regions"
    check := do
      let mut d ← Check.deploy contract 0xa11ce 0x5d
      let pages : List Page.denote :=
        [(41, [⟨[.inl (utf8 long), .inr [12, 15]], rfl⟩,
               ⟨[.inr [], .inl (Abi.counted 32 7)], rfl⟩], Abi.counted 65 19, ()),
         (42, [⟨[.inr [18], .inl [21]], rfl⟩], [23], ())]
      for page in pages do
        let (d₁, _) ← Check.call d 0xa11ce (Abi.request "stage" [Page] (page, ()))
        let (d₂, read) ← Check.call d₁ 0xa11ce (Abi.request "publish" [] ())
        expect "new page" read (reply Page page)
        d := d₂
      let (_, empty) ← Check.call d 0xa11ce (Abi.request "publish" [] ())
      expect "draft cleared" empty (reply Page Page.zero) }

end Pages

def tests : List Test := [kept, keyed, noWords, sumEdges, byField, Pages.kept]

end Tests.Stored
