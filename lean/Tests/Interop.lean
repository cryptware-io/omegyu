import Omegyu
import Omegyu.Check
import Tests.Unit

/-!
# Byte strings and structs between contracts

A guest book calls a greeter through its interface with a string, keeps
the string it answers and counts visits under the visitor's name; it
passes a struct and a fixed array of strings on to the greeter and back.
Here the greeter is a contract of this language and compiled code is run
against the meaning.  `scripts/interop.sh` deploys the same guest book on
a node beside a greeter and a visitor that `solc` compiled, so that
Solidity's own encoder and decoder are on the other side of each call,
and compares the book's ABI with that of the Solidity `IGuestbook`.
-/

namespace Tests.Interop

open Omegyu Omegyu.Dsl Omegyu.Check

/-- A visit: who visits, the greeting and how many visits came before. -/
structure Entry where
  visitor : Address
  greeting : String
  count : U256
  deriving Value

/-- Two names, a fixed array of strings. -/
abbrev Two : Ty := .vector .string 2

/-- The greeter, as another contract calls it. -/
structure IGreeter where
  /-- The greeting of a name. -/
  greet (who : String) : Call String
  /-- The greeting of each of several names. -/
  greetMany (names : List String) : Call (List String)
  /-- The entry for an entry: the greeting of its name, one more visit. -/
  greetEntry (e : Entry) : Call Entry
  /-- The greeting of each of two names. -/
  greetPair (names : Vector String 2) : Call (Vector String 2)
  deriving Interface

/-- The guest book, as a transaction calls it: Solidity's `IGuestbook` of
`scripts/Interop.sol`. -/
structure IGuestbook where
  /-- Keeps the greeter's greeting of a name and counts the visit. -/
  sign (name : String) : Call Unit
  /-- The last greeting kept. -/
  last : View String
  /-- The visits under a name. -/
  visits (name : String) : View U256
  /-- What the greeter answers to each name. -/
  greetings (names : List String) : Call (List String)
  /-- A struct passed to the greeter, and the one it answers back. -/
  stamp (entry : Entry) : Call Entry
  /-- A fixed array of strings passed to the greeter and back. -/
  pair (names : Vector String 2) : Call (Vector String 2)
  deriving Interface

/-- The guest book's storage. -/
structure State where
  host : Address
  greeting : String
  visitsOf : String → U256
  deriving Storable

inductive Event where
  | Signed (visitor : Indexed Address) (greeting : String)
  deriving Events

variable {V : Ty → Type}

def state : StoreOf State := Store.root _

/-- The greeter the book keeps. -/
def host : CodeOf IGreeter.Handle := do return ⟨← state.host.load⟩

def book : IGuestbook.Impl where
  sign name := do
    let answer ← (← host).greet name
    state.greeting ≔ answer
    state.visitsOf[name] += 1
    Event.emit (.Signed caller answer)
  last := state.greeting.load
  visits name := state.visitsOf[name].load
  greetings names := do (← host).greetMany names
  stamp entry := do (← host).greetEntry entry
  pair names := do (← host).greetPair names

def guestbook : Contract :=
  let ctor : Action [Address] Unit := fun greeter => do state.host ≔ greeter
  book.module.deployed "Guestbook" ctor

/-- The greeting of a name. -/
def hello (who : Expr V .string) : Expr V .string :=
  ((text "hello, ").toBytes ++ who.toBytes).toText

/-- A greeter in this language, which answers as the Solidity one of
`scripts/Interop.sol` does. -/
def greeting : IGreeter.Impl where
  greet who := pure (hello who)
  greetMany names :=
    forRange names.count (.const []) fun i greeted => pure (greeted.push (hello (names.item i)))
  greetEntry e := pure (Entry.Expr.mk e.visitor (hello e.greeting) (e.count + 1))
  greetPair names := pure (Expr.vector [hello (names.index 0), hello (names.index 1)])

def greeter : Contract := greeting.module.deployed "Greeter"

def alice : Address := 0xa11ce
def greeterAt : Address := 0x6e
def bookAt : Address := 0xb00c

/-- The bytes of a returned value. -/
def reply (τ : Ty) (v : τ.denote) : Ended := .returned (wordBytes (Values.encode [τ] (v, ())))

def strings : Test :=
  { name := "interop: a string to another contract and back, kept and counted, compiled"
    check := do
      let mut net ← Net.new.deploy greeter alice greeterAt ()
      net ← net.deploy guestbook alice bookAt (greeterAt, ())
      -- A greeting below 32 bytes, and names that make it 32 and more.
      for name in ["Ada", "", String.ofList (List.replicate 25 'x'),
          String.ofList (List.replicate 70 'y'), "Ada"] do
        let bytes := name.toUTF8.toList
        let (signed, _) ← net.call alice bookAt IGuestbook.sign.sig (bytes, ())
        let (asked, answer) ← signed.call alice bookAt IGuestbook.last.sig ()
        expect s!"the greeting of a name of {bytes.length} bytes" answer
          (reply .string ("hello, ".toUTF8.toList ++ bytes))
        net := asked
      let (counted, twice) ← net.call alice bookAt IGuestbook.visits.sig ("Ada".toUTF8.toList, ())
      expect "the visits of a name that signed twice" twice (reply .u256 2)
      let (_, never) ← counted.call alice bookAt IGuestbook.visits.sig ("Bob".toUTF8.toList, ())
      expect "the visits of a name that never signed" never (reply .u256 0)
      for names in [[], ["Ada"], ["Ada", String.ofList (List.replicate 70 'y'), ""]] do
        let each := names.map fun name => name.toUTF8.toList
        let (_, answer) ← counted.call alice bookAt IGuestbook.greetings.sig (each, ())
        expect s!"the greetings of {names.length} names" answer
          (reply (.array .string) (each.map fun name => "hello, ".toUTF8.toList ++ name)) }

def composites : Test :=
  { name := "interop: a struct and a fixed array of strings to another contract and back"
    check := do
      let mut net ← Net.new.deploy greeter alice greeterAt ()
      net ← net.deploy guestbook alice bookAt (greeterAt, ())
      let long := String.ofList (List.replicate 70 'y')
      for name in ["Ada", "", long] do
        let bytes := name.toUTF8.toList
        let (_, answer) ← net.call alice bookAt IGuestbook.stamp.sig ((alice, bytes, 7, ()), ())
        expect s!"the entry of a name of {bytes.length} bytes" answer
          (reply Entry (alice, "hello, ".toUTF8.toList ++ bytes, 8, ()))
      let (_, answer) ← net.call alice bookAt IGuestbook.pair.sig
        (⟨["Ada".toUTF8.toList, long.toUTF8.toList], rfl⟩, ())
      expect "the greetings of two names" answer
        (reply Two ⟨["hello, Ada".toUTF8.toList, ("hello, " ++ long).toUTF8.toList], rfl⟩) }

def tests : List Test := [strings, composites]

end Tests.Interop
