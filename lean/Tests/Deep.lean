import Omegyu.Check
import Omegyu.Dsl.Notation
import Tests.Unit

/-!
# Variables beyond the reach of `DUP`

A contract whose methods keep more than sixteen words alive: parameters,
named values, a pair, and the index and value of a loop, each used from
deeper than `DUP` reaches.  The compiler gives those variables a home off
the stack; the tests check that it had to, and that the compiled code
still does what the contract means, including after memory was used as
scratch by a hash, an event, a revert and a return.
-/

namespace Tests.Deep

open Omegyu Omegyu.Dsl Omegyu.Check

/-- What the contract keeps. -/
structure State where
  total : U256
  book : U256 → U256
  deriving Storable

inductive Event where
  | Seen (first : Indexed U256) (last x y : U256)
  deriving Events

inductive Error where
  | TooBig (first kept : U256)
  deriving Errors

variable {V : Ty → Type} {ι : Operand}

def state : StoreOf State := Store.root _

/-- Names `n` values, each the one before plus a step, and gives them all.
The names are made when the contract is defined, not when it runs. -/
def chain : Nat → Expr V .u256 → Expr V .u256 → Code V ι (List (Expr V .u256))
  | 0, _, _ => pure []
  | n + 1, x, step => do
    let next ← val (x + step)
    return next :: (← chain n next step)

def sum (xs : List (Expr V .u256)) : Expr V .u256 := xs.foldl (· + ·) 0

abbrev eighteen : List Ty := List.replicate 18 .u256

/-- Eighteen parameters, the first used from under the others. -/
def wide : Method .unit :=
  .view "wide" eighteen .u256 fun a b c d e f g h i j k l m n o p q r => do
    return a + b + c + d + e + f + g + h + i + j + k + l + m + n + o + p + q + r

/-- Twenty named values and a pair under them, used after memory served as
scratch for a hash, an event and, when the amount is too big, a revert. -/
def locals : Method .unit :=
  .returning "locals" [.u256, .u256] .u256 fun x y => do
    let both ← (x, y)
    let xs ← chain 20 x y
    let first := xs.headD 0
    let last := xs.getLastD 0
    state.book[first] ≔ last
    Event.emit (.Seen first last both.fst both.snd)
    let kept ← state.book[first].load
    require kept ≤ 1000 else Error.revert (.TooBig first kept)
    state.total += sum xs
    return sum xs + both.fst + both.snd + kept

/-- A loop whose index and value are used from under seventeen values
named in its body, itself under seventeen named outside it. -/
def looped : Method .unit :=
  .view "looped" [.u256, .u256] .u256 fun count x => do
    let outer ← chain 17 x 1
    let result ← forRange count (0 : Expr _ .u256) fun index value => do
      let inner ← chain 17 (value + index) 1
      return inner.getLastD 0 + index + value + outer.headD 0
    return result + outer.getLastD 0 + x

def kept : Method .unit := .view "kept" [.u256] .u256 fun key => state.book[key].load

def module : Module .unit :=
  .ofMethods [wide, locals, looped, kept, .view "total" [] .u256 state.total.load]

/-- The constructor takes eighteen arguments too; they come from memory,
which is scratch, so one out of reach is moved to a cell of its own. -/
def contract : Contract :=
  let init : Constructor (eighteen.map Operand.of) Unit :=
    fun a b c d e f g h i j k l m n o p q r => do
      state.total ≔ a + b + c + d + e + f + g + h + i + j + k + l + m + n + o + p + q + r
  module.deployed "Deep" init (declared := .of Event Error)

def word (n : Nat) : U256 := BitVec.ofNat 256 n

def deployer : Address := 0xa11ce
def address : Address := 0xdee9

def deployed : Except String Deployed :=
  deploy contract deployer address (wordBytes ((List.range 18).map fun i => word (i + 1)))

def returned (n : Nat) : Ended := .returned (wordBytes [word n])

/-- The variables a first pass finds beyond reach. -/
def beyond (code : Compile.LowerM Ir.Code) : Except String Nat := do
  let (program, _) ← Compile.lowered (Compile.slots contract) code
  Compile.Emit.beyond program

def spills : Test :=
  { name := "deep: the contract has variables beyond the reach of DUP"
    check := do
      -- In the runtime: parameters of `wide`, the pair and values of
      -- `locals`, the outer values, the index and the value of `looped`.
      unless (← beyond (Compile.runtime contract)) ≥ 8 do
        throw "the runtime code reaches every variable; the test covers nothing"
      unless (← beyond (Compile.creation contract (← Compile.compile contract).runtime.size)) ≥ 1 do
        throw "the constructor reaches every argument; the test covers nothing" }

def scenario : Test :=
  { name := "deep: variables off the stack hold their values, on both sides"
    check := do
      let d ← deployed
      let (d, r) ← call d deployer (calldata "total" [] [])
      expect "the constructor's sum" r (returned 171)
      let (d, r) ← call d deployer
        (calldata "wide" eighteen ((List.range 18).map fun i => word (10 * i + 1)))
      expect "the sum of eighteen parameters" r (returned 1548)
      -- x = 5, y = 2: the values are 7, 9, …, 45, which sum to 520.
      let (d, r) ← call d deployer (calldata "locals" [.u256, .u256] [word 5, word 2])
      expect "the named values" r (returned (520 + 5 + 2 + 45))
      expect "the event" d.world.logs.size 1
      let (d, r) ← call d deployer (calldata "kept" [.u256] [word 7])
      expect "the word kept under the first value" r (returned 45)
      let (d, r) ← call d deployer (calldata "total" [] [])
      expect "the total" r (returned (171 + 520))
      let (d, r) ← call d deployer (calldata "locals" [.u256, .u256] [word 5, word 100])
      expect "a value too big" r
        (.reverted (calldata "TooBig" [.u256, .u256] [word 105, word 2005]))
      -- A turn makes the value 2 * value + 2 * index + 17 + (x + 1): from
      -- 0 it goes to 21, 65 and 155.  The last outer value is x + 17.
      let (d, r) ← call d deployer (calldata "looped" [.u256, .u256] [word 0, word 3])
      expect "no turn" r (returned (0 + 20 + 3))
      let (d, r) ← call d deployer (calldata "looped" [.u256, .u256] [word 1, word 3])
      expect "one turn" r (returned (21 + 20 + 3))
      let (_, r) ← call d deployer (calldata "looped" [.u256, .u256] [word 3, word 3])
      expect "three turns" r (returned (155 + 20 + 3)) }

def generated : Test :=
  { name := "deep: compiled code and meaning agree on 300 generated calls"
    check := do
      let mut d ← deployed
      let mut g : Gen := ⟨20261212⟩
      let mut returns := 0
      let mut reverts := 0
      for _ in [0:300] do
        let (kind, g1) := g.next 8
        let (x, g2) := g1.next 60
        let (y, g3) := g2.next 60
        let (big, g4) := g3.next 4
        g := g4
        let data :=
          match kind with
          | 0 => calldata "wide" eighteen ((List.range 18).map fun i => word (x * i + y))
          | 1 => calldata "wide" eighteen
            ((List.range 18).map fun i => word (if i = y % 18 then 2 ^ 256 - 1 - x else i))
          | 2 | 3 => calldata "locals" [.u256, .u256] [word x, word (if big = 0 then 50 * y else y)]
          | 4 => calldata "looped" [.u256, .u256] [word (y % 6), word x]
          | 5 => calldata "looped" [.u256, .u256] [word (y % 3), word (2 ^ 256 - 1 - x)]
          | 6 => calldata "kept" [.u256] [word (x + y)]
          | _ => calldata "total" [] []
        let (d', ended) ← call d deployer data
        d := d'
        match ended with
        | .returned _ => returns := returns + 1
        | .reverted _ => reverts := reverts + 1
      unless returns ≥ 100 ∧ reverts ≥ 30 do
        throw s!"{returns} calls returned and {reverts} reverted" }

def tests : List Test := [spills, scenario, generated]

end Tests.Deep
