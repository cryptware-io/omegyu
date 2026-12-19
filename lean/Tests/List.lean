import Omegyu.Std.Data.List
import Tests.Abi

/-!
# Lists in storage, compiled

A contract that keeps numbers and names in two lists of `Std.List`, run as
compiled code and as its meaning call by call: values pushed, read,
replaced, popped until the list is empty and read back whole as an array,
with the failures at an index from the length on and of `pop` on an empty
list.  The answers are written out by hand; the laws of
`Omegyu/Std/Data/List/Law.lean` are not tested again here.
-/

namespace Tests.List

open Omegyu Omegyu.Dsl
open Tests.Abi (request reply counted)

/-- Two lists. -/
structure State where
  numbers : List U256
  names : List String
  deriving Storable

def state : StoreOf State := Store.root _

structure Stats where
  total : U256
  deriving Value

example : Action [Stats] U256 := fun seed => do
  let result ← state.numbers.fold seed fun item acc => do
    return .mk (acc.total + (← item.load))
  return result.total

namespace Method

def length : Method .unit := .view "length" [] .u256 state.numbers.length

def get : Method .unit := .view "get" [.u256] .u256 fun i => state.numbers.getAt i

def set : Method .unit := .procedure "set" [.u256, .u256] fun i x => state.numbers.setAt i x

def push : Method .unit := .procedure "push" [.u256] fun x => state.numbers.push x

def pop : Method .unit := .returning "pop" [] .u256 state.numbers.pop

def all : Method .unit := .view "all" [] (.array .u256) state.numbers.toArray

def addName : Method .unit := .procedure "addName" [.string] fun x => state.names.push x

def name : Method .unit := .view "name" [.u256] .string fun i => state.names.getAt i

def popName : Method .unit := .returning "popName" [] .string state.names.pop

def allNames : Method .unit := .view "names" [] (.array .string) state.names.toArray

end Method

def stored : Contract :=
  (Module.ofMethods
      [Method.length, Method.get, Method.set, Method.push, Method.pop, Method.all,
        Method.addName, Method.name, Method.popName, Method.allNames]).deployed
    "Stored"

/-- The contract's storage is the root of its state, and it declares no
error: the lists fail with Solidity's panics. -/
example : stored.roots = [(Root.of State).decl] ∧ stored.errors = [] := by
  decide +kernel

/-- The revert of an index from the length on, whatever the two are:
Solidity's `Panic(0x32)`. -/
def outOfRange (_i _n : Nat) : Check.Ended := .reverted (Failure.panic 0x32).data

/-- The revert of `pop` on an empty list: Solidity's `Panic(0x31)`. -/
def empty : Check.Ended := .reverted (Failure.panic 0x31).data

/-- Calls the contract on both sides, in order, and fails unless each call
ended as expected. -/
def steps (d : Check.Deployed) : List (String × ByteArray × Check.Ended) → Except String Unit
  | [] => pure ()
  | (what, data, expected) :: rest => do
    let (d, ended) ← Check.call d 0xa11ce data
    expect what ended expected
    steps d rest

def number (n : Nat) : Values [.u256] := (BitVec.ofNat 256 n, ())

def numbersKept : Test :=
  { name := "list: numbers pushed, read, replaced and popped, compiled against meaning"
    check := do
      steps (← Check.deploy stored 0xa11ce 0x7074) <|
        [ ("the length at first", request "length" [] (), reply .u256 0),
          ("get(0) of none", request "get" [.u256] (number 0), outOfRange 0 0),
          ("pop of none", request "pop" [] (), empty) ]
        ++ [7, 8, 9].map (fun x =>
          (s!"push({x})", request "push" [.u256] (number x), reply .unit ()))
        ++ [ ("the length after three", request "length" [] (), reply .u256 3),
          ("get(0)", request "get" [.u256] (number 0), reply .u256 7),
          ("get(2)", request "get" [.u256] (number 2), reply .u256 9),
          ("get(3)", request "get" [.u256] (number 3), outOfRange 3 3),
          ("get of the last index a word has",
            request "get" [.u256] (number (2 ^ 256 - 1)), outOfRange (2 ^ 256 - 1) 3),
          ("set(1, 80)", request "set" [.u256, .u256] (1, 80, ()), reply .unit ()),
          ("get(1) after set", request "get" [.u256] (number 1), reply .u256 80),
          ("set(3, 1)", request "set" [.u256, .u256] (3, 1, ()), outOfRange 3 3),
          ("all", request "all" [] (), reply (.array .u256) [7, 80, 9]),
          ("pop", request "pop" [] (), reply .u256 9),
          ("the length after pop", request "length" [] (), reply .u256 2),
          ("get(2) after pop", request "get" [.u256] (number 2), outOfRange 2 2),
          ("push(10) where 9 was", request "push" [.u256] (number 10), reply .unit ()),
          ("all after push", request "all" [] (), reply (.array .u256) [7, 80, 10]) ]
        ++ [10, 80, 7].map (fun x =>
          (s!"pop of {x}", request "pop" [] (), reply .u256 (BitVec.ofNat 256 x)))
        ++ [ ("pop of none again", request "pop" [] (), empty),
          ("all of none", request "all" [] (), reply (.array .u256) []),
          ("the length at the end", request "length" [] (), reply .u256 0) ] }

def namesKept : Test :=
  { name := "list: strings beside numbers, below and above a word, compiled against meaning"
    check := do
      let long := counted 40 65
      steps (← Check.deploy stored 0xa11ce 0x7075) <|
        [counted 1 97, long, []].map (fun x =>
          (s!"addName of {x.length} bytes", request "addName" [.string] (x, ()), reply .unit ()))
        ++ [ ("push(5)", request "push" [.u256] (number 5), reply .unit ()),
          ("name(1)", request "name" [.u256] (number 1), reply .string long),
          ("name(3)", request "name" [.u256] (number 3), outOfRange 3 3),
          ("names", request "names" [] (), reply (.array .string) [counted 1 97, long, []]),
          ("popName of the empty string", request "popName" [] (), reply .string []),
          ("popName of 40 bytes", request "popName" [] (), reply .string long),
          ("names after two pops", request "names" [] (), reply (.array .string) [counted 1 97]),
          ("addName of 33 bytes where 40 were",
            request "addName" [.string] (counted 33 66, ()), reply .unit ()),
          ("names at the end", request "names" [] (),
            reply (.array .string) [counted 1 97, counted 33 66]),
          ("the numbers beside them", request "all" [] (), reply (.array .u256) [5]) ] }

def tests : List Test := [numbersKept, namesKept]

end Tests.List
