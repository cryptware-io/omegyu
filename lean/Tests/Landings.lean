import Omegyu.Check
import Omegyu.Dsl.Notation
import Tests.Unit

/-!
# Wide values across branches and loops

Every word of the selected array reaches the return data. The first and
last words change on each turn, with the next value of each reading the
previous value of the other.
-/

namespace Tests.Landings

open Omegyu Omegyu.Dsl Omegyu.Check

abbrev Row : Ty := .vector .u256 20

def selectRow : Method .unit :=
  .view "selectRow" [.bool, Row, Row, .u256] Row fun choose x y z => do
    let row ← branch choose (pure x) (pure y)
    return row.update 9 (row.index 9 + z)

def turnRows : Method .unit :=
  .view "turnRows" [Row, .u256, .u256] Row fun xs n bias => do
    let row ← forRange n xs fun i row => do
      let a ← val (row.index 19 + i)
      let b ← val (row.index 0 + bias)
      return (row.update 0 a).update 19 b
    return row.update 10 (row.index 10 + bias)

def divide : Method .unit :=
  .view "divide" [.wide 6, .wide 6] (.wide 6) fun x y => pure (x / y)

def contract : Contract :=
  (Module.ofMethods [selectRow, turnRows, divide]).deployed "Landings"

def sequenceFrom (offset : Nat) : List U256 :=
  (List.range 20).map fun i => BitVec.ofNat 256 (offset + i)

def scenario : Test :=
  { name := "wide landings: twenty-word branches and loops, 2048-bit division"
    check := do
      let d ← Check.deploy contract 0xa11ce 0x6a
      let x := sequenceFrom 1
      let y := sequenceFrom 21
      for (choice, row, changed) in [(1, x, 17), (0, y, 37)] do
        let (_, out) ← Check.call d 0xa11ce (calldata "selectRow" [.bool, Row, Row, .u256]
          ([choice] ++ x ++ y ++ [7]))
        expect "chosen row" out (.returned (wordBytes (row.set 9 changed)))
      for (turns, first, last) in [(0, 1, 20), (1, 20, 8), (3, 29, 16)] do
        let (_, out) ← Check.call d 0xa11ce (calldata "turnRows" [Row, .u256, .u256]
          (x ++ [turns, 7]))
        let expected := ((x.set 0 first).set 10 18).set 19 last
        expect "updated row" out (.returned (wordBytes expected))
      let a := 2 ^ 1792 + 123
      let b := 2 ^ 256 + 1
      let (_, out) ← Check.call d 0xa11ce (calldata "divide" [.wide 6, .wide 6]
        (Limbs.ofNat 8 a ++ Limbs.ofNat 8 b))
      expect "long division" out (.returned (wordBytes (Limbs.ofNat 8 (a / b)))) }

end Tests.Landings
