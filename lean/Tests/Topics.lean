import Omegyu.Check
import Tests.Abi

/-!
# Indexed parameters of every type

Known answers from outside this code: what `cast keccak` printed for the
topics of an indexed string, array of words, struct with a string, array
of strings and array of arrays, each hashed from its words in place as the
ABI has it.  Then a contract that emits them, run as compiled code against
its meaning call by call.  `scripts/interop.sh` emits the same events from
this contract and from Solidity's `Topics` and compares their topics.
-/

namespace Tests.Topics

open Omegyu Omegyu.Dsl Omegyu.Check
open Tests.Abi (reply utf8)

/-- A struct with a byte string. -/
structure Note where
  id : U256
  text : String
  deriving Value

inductive Event where
  | Named (name : Indexed String) (n : U256)
  | Listed (xs : Indexed (Array U256)) (n : U256)
  | Noted (note : Indexed Note) (n : U256)
  | Texts (texts : Indexed (Array String))
  | Rows (rows : Indexed (Array (Array U256)))
  | Units (units : Indexed (Array Unit)) (pair : Indexed (Vector String 2))
  deriving Events

namespace Method

def named : Method .unit :=
  .procedure "named" [.string, .u256] fun s n => Event.emit (.Named s n)
def listed : Method .unit :=
  .procedure "listed" [.array .u256, .u256] fun xs n => Event.emit (.Listed xs n)
def noted : Method .unit := .procedure "noted" [Note, .u256] fun x n => Event.emit (.Noted x n)
def texts : Method .unit := .procedure "texts" [.array .string] fun xs => Event.emit (.Texts xs)
def rows : Method .unit := .procedure "rows" [.array (.array .u256)] fun xs => Event.emit (.Rows xs)
def units : Method .unit :=
  .procedure "units" [.array .unit, .vector .string 2] fun xs p => Event.emit (.Units xs p)

end Method

def contract : Contract :=
  (Module.ofMethods
      [Method.named, Method.listed, Method.noted, Method.texts, Method.rows, Method.units]).deployed
    "Topics"

/-- A string of more than 32 bytes. -/
def long : String := "a name of more than thirty-two bytes, to take two words"

def note (id : U256) (text : String) : (Ty.of Note).denote := toVal (Note.mk id text)

/-- A word as a number. -/
def topic (digits : String) : List U256 := Tests.Abi.words digits

/-- What `cast keccak` printed for the words in place. -/
def known : Test :=
  { name := "topics: indexed strings, arrays and structs hash their words in place, as cast has it"
    check := do
      expect "a string" (Ty.string.topic (utf8 "hello"))
        (topic "1c8aff950685c2ed4bc3174f3472287b56d9517b9c948127319a09a7a36deac8")
      expect "an array of words" ((Ty.array .u256).topic [1, 2])
        (topic "e90b7bceb6e7df5418fb78d8ee546e97c83a08bbccc01a0644d599ccd2a7c2e0")
      expect "the empty array" ((Ty.array .u256).topic [])
        (topic "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
      expect "a struct with a short string" ((Ty.of Note).topic (note 7 "hi"))
        (topic "7daef431f37c1d4d1f8ac1f0fe1b727fee9de6563dd3fe60ab42e09bb0b1ab55")
      expect "with a long one" ((Ty.of Note).topic (note 7 long))
        (topic "207b3e31c10a136cd6606a73ec4b515b88b5cc3b50e7ec4207a1cd39b92680fc")
      expect "an array of strings" ((Ty.array .string).topic [utf8 "ab", [], utf8 long])
        (topic "67bfa8ce1566bc70b704153826754614a7d29a10b267bc46f708f8d4852a5fb3")
      expect "an array of arrays" ((Ty.array (.array .u256)).topic [[1, 2], [], [3]])
        (topic "6e0c627900b24bd432fe7b1f713f1b0744091a646a9fe4a65a18dfed21f2949c")
      expect "the event of a struct" [signatureHash "Noted" Event.Noted.decl.params]
        (topic "35979073f09be6f1459af32b4a5dc2137927372c11543d3cf70cb4144d4b4fe6")
      expect "of an array" [signatureHash "Listed" Event.Listed.decl.params]
        (topic "01849afdcca65d8df6895f8db7c2cf074569ca46f49b31e69971e25f4b308478") }

/-- Sends the calls in turn, each expected to return nothing, on every side. -/
def emitted (net : Net) : List (Sig × List U256) → Except String Net
  | [] => pure net
  | (sig, args) :: rest => do
    let (net, ended) ← net.send 0xa11ce 0x70 sig args
    expect sig.name ended (reply .unit ())
    emitted net rest

def compiled : Test :=
  { name := "topics: compiled code emits the topics of every type as the meaning"
    check := do
      let net ← Net.new.deploy contract 0xa11ce 0x70 ()
      let call (m : Method .unit) (args : Values m.params) := (m.sig, Values.encode m.params args)
      let _ ← emitted net
        [ call Method.named (utf8 "hello", 1, ()), call Method.named ([], 2, ()),
          call Method.named (utf8 long, 3, ()), call Method.listed ([1, 2], 4, ()),
          call Method.listed ([], 5, ()), call Method.noted (note 7 "hi", 6, ()),
          call Method.noted (note 7 long, 7, ()), call Method.noted (note 0 "", 8, ()),
          call Method.texts ([utf8 "ab", [], utf8 long], ()), call Method.texts ([], ()),
          call Method.rows ([[1, 2], [], [3]], ()), call Method.rows ([[]], ()),
          call Method.units ([(), (), ()], ⟨[utf8 "a", utf8 long], rfl⟩, ()),
          call Method.units ([], ⟨[[], []], rfl⟩, ()) ] }

def tests : List Test := [known, compiled]

end Tests.Topics
