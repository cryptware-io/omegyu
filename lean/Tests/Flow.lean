import Omegyu.Check
import Omegyu.Dsl.Notation
import Tests.Unit

/-!
# Paths that meet

A contract whose methods branch where code follows: a value chosen by a
condition, a pair chosen by one, a condition whose second operand can fail
and is computed only when needed, a branch in a loop's turn, a loop in a
branch, and a write under a condition.  The compiler joins the paths at a
point the stack reaches in one layout; the tests check known answers and
that compiled code and meaning agree on generated calls, among them calls
that fail on one path only.
-/

namespace Tests.Flow

open Omegyu Omegyu.Dsl Omegyu.Check

section Authoring

variable {V : Ty → Type} {ι : Operand} (x y : Expr V .u256) (flag : Expr V .bool)

-- A configuration choice and an on-chain choice can have the same result type.
example (enabled : Bool) : (if enabled then x else y) = ite (enabled = true) x y := rfl
example (p : Prop) [Decidable p] : (if p then x else y) = ite p x y := rfl
example : (if flag then x else y) = Expr.ite flag x y := rfl
example : (if x < y then x else y) = Expr.ite (.lt x y) x y := rfl
example (p : Bool) : (p && flag) = Expr.and (.const p) flag := rfl
example (a b : Nat) : (a < b && a != 0) = and (decide (a < b)) (bne a 0) := rfl
example (xs : Expr V (.array .u256)) : xs[x] = xs.item x := rfl
example (xs : Expr V (.vector .u256 2 (by decide))) : xs[x] = xs.index x := rfl

private def cap : U256 := 31
private def quote : Formula [U256] U256 := fun total => cap - total

private def room : Action [U256] U256 := fun total => do
  let left ← cap - total
  return left + left

-- Both uses read the same variable. The subtraction is evaluated only once.
example : room (ι := ι) x = (val (quote x) >>= fun left => pure (left + left)) := rfl

private def checked : Action [U256] U256 := fun total => do
  let _ ← cap - total
  if total == 31 then return 1
  return 2

private def advance : Action [U256] U256 := fun n => do
  let mut next := n
  if next < 3 then next := next + 1
  return next

-- The continuation stays outside a regular branch, even for an effect-only arm.
example : (do
    if x > 1 then panicWith 7
    return x + 8 : Code V ι (Expr V .u256)) =
    (whenever (x > 1) (panicWith 7) >>= fun _ => pure (x + 8)) := rfl

example : Action [U32] (Bool × U32 × U32) := fun n => do
  let k ← (3 : U32)
  return (n == 1, k, n)

-- Ordinary Lean pairs still destructure in host code.
example : Bool × Nat → Nat
  | (true, n) => n
  | (false, _) => 0

end Authoring

structure State where
  cell : U256
  deriving Storable

def state : StoreOf State := Store.root _

/-- Two values each chosen by a condition, on arms that can fail. -/
def pick : Method .unit :=
  .view "pick" [.u256, .u256] .u256 fun x y => do
    let m ← if x < y then pure (y - x) else pure (x - y)
    let n ← if m < 10 then pure (m * 2) else pure (m + 1)
    return m + n + x

/-- Conditions whose second operand fails when the first decides. -/
def both : Method .unit :=
  .view "both" [.u256, .u256] .u256 fun x y => do
    let a ← (if x != 0 && y / x > 2 then y / x else 7)
    let b ← (if x == 0 || y % x == 1 then x else x - 1)
    return a + b

/-- A pair chosen by a condition. -/
def pair : Method .unit :=
  .view "pair" [.u256, .u256] .u256 fun x y => do
    let p ← if x < y then (x, y) else (y, x)
    return p.snd - p.fst

/-- A branch in each turn of a loop. -/
def loopIf : Method .unit :=
  .view "loopIf" [.u256, .u256] .u256 fun n x => do
    forRange n x fun i acc => do
      let step ← if i % 2 == 0 then pure (acc + i) else pure (acc * 2)
      return step + 1

/-- A loop on one arm of a branch. -/
def ifLoop : Method .unit :=
  .view "ifLoop" [.u256, .u256] .u256 fun n x => do
    let r ← if x < 5 then forRange n x (fun i acc => pure (acc + i)) else pure x
    return r + n

/-- A write under a condition, then a read. -/
def stored : Method .unit :=
  .returning "stored" [.u256] .u256 fun x => do
    if x > 3 then
      state.cell ≔ x
    let kept ← state.cell.load
    return kept + x

def module : Module .unit := .ofMethods [pick, both, pair, loopIf, ifLoop, stored,
  .view "checked" [U256] U256 checked, .view "advance" [U256] U256 advance]

def contract : Contract := module.deployed "Flow"

def word (n : Nat) : U256 := BitVec.ofNat 256 n

def deployer : Address := 0xa11ce
def address : Address := 0xf10

def deployed : Except String Deployed := deploy contract deployer address (wordBytes [])

def returned (n : Nat) : Ended := .returned (wordBytes [word n])

def two (name : String) (x y : Nat) : ByteArray :=
  calldata name [.u256, .u256] [word x, word y]

def answers : Test :=
  { name := "flow: paths that meet give the value of the path taken"
    check := do
      let d ← deployed
      let one (name : String) (x : U256) := calldata name [U256] [x]
      for (input, output) in [(one "checked" 32, Ended.reverted (Failure.panic 0x11).data),
          (one "checked" 31, returned 1), (one "checked" 30, returned 2),
          (one "advance" 0, returned 1), (one "advance" 5, returned 5)] do
        expect "strict evaluation, early return and reassignment" (← call d deployer input).2 output
      let (d, r) ← call d deployer (two "pick" 3 10)
      expect "the difference, doubled" r (returned 24)
      let (d, r) ← call d deployer (two "pick" 20 5)
      expect "the other difference, stepped" r (returned 51)
      let (d, r) ← call d deployer (two "both" 0 9)
      expect "a zero divisor is never divided by" r (returned 7)
      let (d, r) ← call d deployer (two "both" 2 9)
      expect "both second operands computed" r (returned 6)
      let (d, r) ← call d deployer (two "both" 3 9)
      expect "the second operands decide" r (returned 5)
      let (d, r) ← call d deployer (two "pair" 3 10)
      expect "a pair in order" r (returned 7)
      let (d, r) ← call d deployer (two "pair" 10 3)
      expect "a pair exchanged" r (returned 7)
      let (d, r) ← call d deployer (two "loopIf" 3 1)
      expect "a branch in each turn" r (returned 8)
      let (d, r) ← call d deployer (two "ifLoop" 3 2)
      expect "the arm with the loop" r (returned 8)
      let (d, r) ← call d deployer (two "ifLoop" 3 9)
      expect "the arm without it" r (returned 12)
      let (d, r) ← call d deployer (calldata "stored" [.u256] [word 5])
      expect "a write under a condition that holds" r (returned 10)
      let (_, r) ← call d deployer (calldata "stored" [.u256] [word 1])
      expect "no write under one that does not" r (returned 6) }

def generated : Test :=
  { name := "flow: compiled code and meaning agree on 300 generated calls"
    check := do
      let mut d ← deployed
      let mut g : Gen := ⟨20261213⟩
      let mut returns := 0
      let mut reverts := 0
      for _ in [0:300] do
        let (kind, g1) := g.next 6
        let (x, g2) := g1.next 12
        let (y, g3) := g2.next 12
        let (big, g4) := g3.next 5
        g := g4
        -- One call in five has an operand near the top of the range, where
        -- one path overflows and the other does not.
        let x := if big = 0 then 2 ^ 256 - 1 - x else x
        let data :=
          match kind with
          | 0 => two "pick" x y
          | 1 => two "both" x y
          | 2 => two "pair" x y
          | 3 => two "loopIf" (y % 7) x
          | 4 => two "ifLoop" (y % 7) x
          | _ => calldata "stored" [.u256] [word x]
        let (d', ended) ← call d deployer data
        d := d'
        match ended with
        | .returned _ => returns := returns + 1
        | .reverted _ => reverts := reverts + 1
      unless returns ≥ 150 ∧ reverts ≥ 15 do
        throw s!"{returns} calls returned and {reverts} reverted" }

def tests : List Test := [answers, generated]

end Tests.Flow
