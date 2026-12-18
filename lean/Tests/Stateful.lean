import Omegyu
import Omegyu.Check
import Tests.Unit

/-!
# A callee with state of its own

A counter answers one more each time it is asked; an asker asks it twice
within one call.  The intermediate code's machine holds the other accounts
(`Ir.Machine.world`), so its two calls answer 1 and 2, as the meaning's
and the machine's do, and the count the counter keeps after each
transaction is compared on all three sides by `Check.Net`.

Before the machine held the other accounts, a context's calls were a
function of the caller's machine alone: answered from the counter's state
at the start of the transaction (`Check.Net.answer` reading the chain's
accounts instead of the machine's), the intermediate code returns 1001 and
this test fails.
-/

namespace Tests.Stateful

open Omegyu Omegyu.Dsl Omegyu.Check

/-- The counter, as another contract calls it. -/
structure ICounter where
  /-- One more than its last answer, from 1. -/
  next : Call U256
  deriving Interface

/-- The asker, as a transaction calls it. -/
structure IAsker where
  /-- The next two answers of a counter: the first in thousands, plus the
  second. -/
  twice (counter : Address) : Call U256
  deriving Interface

/-- What the counter keeps. -/
structure Count where
  count : U256
  deriving Storable

variable {V : Ty → Type}

def state : StoreOf Count := Store.root _

/-- The counter at an address. -/
def counterOf (a : Expr V .address) : ICounter.Handle V := ⟨a⟩

def counting : ICounter.Impl where
  next := do
    state.count += 1
    state.count.load

def asking : IAsker.Impl where
  twice counter := do
    let first ← (counterOf counter).next
    let second ← (counterOf counter).next
    return first * 1000 + second

def counter : Contract := counting.module.deployed "Counter"

def asker : Contract := asking.module.deployed "Asker"

def alice : Address := 0xa11ce
def counterAt : Address := 0xc0
def askerAt : Address := 0xa5

def word (n : Nat) : U256 := BitVec.ofNat 256 n

def twice : Test :=
  { name := "stateful callee: two calls in a transaction answer 1 then 2, on all three sides"
    check := do
      let net ← Net.new.deploy counter alice counterAt ()
      let net ← net.deploy asker alice askerAt ()
      -- The intermediate code alone: its answer and the count it leaves.
      let some program := net.programs.find? (·.address == askerAt)
        | throw "the asker has no intermediate code"
      let .ok funded := net.chain.funded alice askerAt 0
        | throw "the transaction is not funded"
      let data := calldata "twice" [.address] [counterAt.setWidth 256]
      let some world := net.world.transfer alice askerAt 0
        | throw "the machine did not fund the transaction"
      match net.intermediate program alice data 0 funded world with
      | .returned out m =>
        expect "the intermediate code's answer" out (wordBytes [word 1002])
        expect "the count the intermediate code leaves"
          ((fixedLocs counter).map fun (_, slot) => (m.world.sload counterAt slot).toNat) [2]
      | _ => throw "the intermediate code did not return"
      -- All three sides, twice: the count lasts from one transaction to the next.
      let (net, first) ← net.call alice askerAt IAsker.twice.sig (counterAt, ())
      expect "the first transaction" first (.returned (wordBytes [word 1002]))
      let (_, second) ← net.call alice askerAt IAsker.twice.sig (counterAt, ())
      expect "the second transaction" second (.returned (wordBytes [word 3004])) }

def tests : List Test := [twice]

end Tests.Stateful
