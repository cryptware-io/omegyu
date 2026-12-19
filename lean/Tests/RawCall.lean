import Tests.Stateful
import Examples.Assets.Wrapped

/-!
# Dispatch on arbitrary bytes

Compare the source world, IR and deployed bytecode on raw transactions.
A short selector must revert, while a trailing partial word is harmless
for a method with no arguments.

In isolated copies the inventory checks below rejected hiding the raw
call, omitting its computed payment and counting the default zero as a
payment. The unchanged copy passed.
-/

namespace Tests.RawCall

open Omegyu Omegyu.Check Tests.Stateful

def dispatch : Test :=
  { name := "raw calldata reaches methods, receivers and accounts without code"
    check := do
      let net ← (Net.new.fund alice 100).deploy counter alice counterAt ()
      let net ← net.deploy Examples.Wrapped.contract alice askerAt ()
      let next := (calldata ICounter.next.sig.name [] []).data.toList
      let (net, first) ← net.transact alice counterAt (.raw (next ++ [0xaa]))
      expect "trailing byte" first (.returned (wordBytes [1]))
      let (net, short) ← net.transact alice counterAt (.raw (next.take 3))
      expect "short selector" short (.reverted .empty)
      let (net, rejected) ← net.transact alice counterAt (.raw next) 1
      expect "nonpayable method" rejected (.reverted .empty)
      let (net, second) ← net.transact alice counterAt (.raw next)
      expect "count after both reverts" second (.returned (wordBytes [2]))
      let (net, received) ← net.transact alice askerAt (.raw []) 7
      expect "receive" received (.returned .empty)
      expect "receiver balance" (net.chain.balance askerAt) 7
      let target : Address := 0xb0b
      let (net, paid) ← net.transact alice target (.raw [0x01]) 9
      expect "no code" paid (.returned .empty)
      expect "paid balance" (net.world.account target).balance 9
      expect "sender balance" (net.chain.balance alice) 84 }

/-- The test contract passes the caller's bytes through unchanged. -/
structure IRelay where
  forward (target : Address) (payload : Bytes) (amount : U256) : Payable Bool
  probe (target : Address) (payload : Bytes) : Call Bool
  checked (target : Address) (amount : U256) : Call Bool
  deriving Interface

open Omegyu.Dsl

def tryCall : Action [Address, Bytes, U256] Bool := fun target payload amount =>
  rawCall target payload amount

def relay : IRelay.Impl where
  forward := tryCall
  probe target payload := rawCall target payload
  checked target amount := rawCall target (raw []) (amount - 1)

def contract : Contract := relay.module.deployed "Relay"

example : contract.calls = [.raw] ∧ contract.pays = true := by decide +kernel

example : Stmt.gather Stmt.paid (rawCall (V := Blank) (ι := .unit) (.const 1) (raw [])).toStmt =
    [] := rfl

def outgoing : Test :=
  { name := "raw CALL returns a flag, rolls back failed payments and preserves argument failures"
    check := do
      let net ← (Net.new.fund alice 100).deploy counter alice counterAt ()
      let net ← net.deploy contract alice askerAt ()
      let next := (calldata ICounter.next.sig.name [] []).data.toList
      let success := Ended.returned (wordBytes [1])
      let failure := Ended.returned (wordBytes [0])
      let (net, first) ← net.call alice askerAt IRelay.probe.sig
        (counterAt, next ++ List.replicate 29 0xff, ())
      expect "33-byte call with nonempty reply" first success
      let (net, short) ← net.call alice askerAt IRelay.probe.sig (counterAt, next.take 3, ())
      expect "malformed selector" short failure
      let (net, refused) ← net.call alice askerAt IRelay.forward.sig (counterAt, next, 4, ()) 10
      expect "callee revert" refused failure
      expect "payment rolled back" (net.chain.balance askerAt) 10
      let (net, count) ← net.call alice counterAt ICounter.next.sig ()
      expect "only the successful subcall counted" count (.returned (wordBytes [2]))
      let target : Address := 0xb0b
      let (net, broke) ← net.call alice askerAt IRelay.forward.sig (target, [], 11, ())
      expect "insufficient balance" broke failure
      let (net, paid) ← net.call alice askerAt IRelay.forward.sig (target, [0xab], 7, ())
      expect "no code" paid success
      expect "retained balance" (net.world.account askerAt).balance 3
      expect "payment" (net.world.account target).balance 7
      let (_, panic) ← net.call alice askerAt IRelay.checked.sig (target, 0, ())
      expect "argument underflow" panic (.reverted (Failure.panic 0x11).data) }

structure IReader where
  inspect (first second : Address) (payload : Bytes) (expected : Bool) : View Bytes
  deriving Interface

/-- Save both replies. The first must survive the second STATICCALL. -/
def reader : IReader.Impl where
  inspect first second payload expected := do
    let (ok, left) ← staticCall first payload
    let (failed, right) ← staticCall second (raw [0xa1, 0xb2, 0xc3])
    requireElse (ok == expected) (panicWith 0x01)
    requireElse (failed == false) (panicWith 0x01)
    return left ++ right

/-- The reader accepts any static target. It cannot send ether, call
a mutable method, create a contract or delegate. -/
def inspector : RestrictedContract :=
  (reader.module.deployed "Inspector").restrict fun _ => { reads := fun _ => True }

example {ι : Operand} (c : Context) (data : Expr Ty.denote .bytes) :
    Stmt.Limited (ι := ι) c (.readOnly [4]) (.staticCall (.const 4, data, ())) := by
  restrict_calls

example {ι : Operand} (c : Context) (data : Expr Ty.denote .bytes) :
    ¬Stmt.Limited (ι := ι) c (.readOnly [4]) (.staticCall (.const 5, data, ())) := by
  intro law
  have bad : (5 : Address) ∈ [4] := law.read_allowed (to := 5) rfl
  exact (by decide : (5 : Address) ∉ [4]) bad

example {ι : Operand} (c : Context) (gas : CallGas) (data : Expr Ty.denote .bytes) :
    Stmt.Limited (ι := ι) c (.readOnly [4]) (.staticCall (.const 4, data, ()) gas) := by
  restrict_calls

example : inspector.calls = [.staticCall] ∧ inspector.pays = false := by decide +kernel

/-- Byte-level foreign runtimes for exact non-ABI returns and failures.
The third runtime attempts SSTORE, which is forbidden in a static frame. -/
def withReaders (net : Net) : Net :=
  let echo : Address := 0x111
  let refuse : Address := 0x222
  let write : Address := 0x333
  let world := net.world.installCode echo ⟨#[0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0xf3]⟩
  let world := world.installCode refuse ⟨#[0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0xfd]⟩
  let world := world.installCode write ⟨#[0x60, 0x01, 0x5f, 0x55, 0x00]⟩
  let source := { net.chain.world with staticCall := fun _ target input _ =>
    if target = echo then (true, input) else if target = refuse then (false, input)
    else if target = write then (false, []) else (true, []) }
  { net with
    world, addresses := echo :: refuse :: write :: net.addresses
    chain := { net.chain with world := source } }

def reading : Test :=
  { name := "STATICCALL preserves the exact success and failure payloads across repeated reads"
    check := do
      let net ← Net.new.deploy inspector alice askerAt ()
      let net := withReaders net
      for n in [0, 1, 3, 31, 32, 33, 63, 64, 65, 511] do
        let data := (List.range n).map fun i => UInt8.ofNat (i + 1)
        for (to, expected, bytes) in [(0x111, true, data), (0x222, false, data),
            (0x333, false, []), (0x444, true, [])] do
          let (_, ended) ← net.call alice askerAt IReader.inspect.sig
            (to, 0x222, data, expected, ())
          let out := wordBytes (Values.encode [.bytes] (bytes ++ [0xa1, 0xb2, 0xc3], ()))
          expect s!"{n} bytes" ended (.returned out) }

structure IFrame where
  original (target : Address) : View Bytes
  installed (target : Address) : View Bool
  deny : View Unit
  deriving Interface

def frame : IFrame.Impl where
  original _ := msgData
  installed target := hasCode target
  deny := panicWith 0x01

def init : Action [U256] Unit := fun _ => do
  let input ← msgData
  requireElse (input.length == 0) (panicWith 1)
  let live ← hasCode self
  requireElse (live == false) (panicWith 1)

def observer := frame.module.deployed "Observer" init

def inspect : Test :=
  { name := "exact frame input survives decoding and code appears only after deployment"
    check := do
      let net ← Net.new.deploy observer alice askerAt (123, ())
      let net ← net.deploy counter alice counterAt ()
      let sig := IFrame.original.sig
      let args : Values sig.params := (alice, ())
      let payload := (Request.method sig (Values.encode sig.params args)).data.data.toList
      let (_, typed) ← net.call alice askerAt sig args
      expect "typed input" typed (.returned (wordBytes (Values.encode [.bytes] (payload, ()))))
      for n in [1, 27, 28, 29, 60, 61, 500] do
        let input := payload ++ List.replicate n 0xa7
        let (_, got) ← net.transact alice askerAt (.raw input)
        expect "trailing data" got (.returned (wordBytes (Values.encode [.bytes] (input, ()))))
      for (target, present) in [(alice, false), (askerAt, true), (counterAt, true), (2, false)] do
        let (_, got) ← net.call alice askerAt IFrame.installed.sig (target, ())
        expect "code" got (.returned (wordBytes [if present then 1 else 0])) }

def installedRead : Test :=
  { name := "raw STATICCALL enters installed code and returns the exact view or revert bytes"
    check := do
      let net ← Net.new.deploy observer alice counterAt (123, ())
      let net ← net.deploy inspector alice askerAt ()
      let live := (Request.method IFrame.installed.sig [askerAt.toWord]).data.data.toList
      let echo := (Request.method IFrame.original.sig [alice.toWord]).data.data.toList ++ [0xab]
      let deny := (Request.method IFrame.deny.sig []).data.data.toList
      for (input, ok, reply) in [(live, true, wordBytes [1]),
          (deny, false, (Failure.panic 0x01).data),
          (echo, true, wordBytes (Values.encode [.bytes] (echo, ()))),
          ([0x99, 0x98], false, ByteArray.empty)] do
        let (_, got) ← net.call alice askerAt IReader.inspect.sig
          (counterAt, counterAt, input, ok, ())
        let bytes := wordBytes (Values.encode [.bytes] (reply.data.toList, ()))
        expect "installed view" got (.returned bytes) }

def tests : List Test := [dispatch, outgoing, reading, inspect, installedRead]

end Tests.RawCall
