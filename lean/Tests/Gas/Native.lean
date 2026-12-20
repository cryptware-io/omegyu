import Omegyu.Evm.Prague.Precompile.Law
import Omegyu.Compile.Resources.Children
import Omegyu.Evm.Gas.Transaction
import Omegyu.Evm.Gas.Usage
import Omegyu.Check
import Omegyu.Logic.World
import Tests.DoubleHash
import Tests.Gas.Transaction

/-! # Prague native billing at transaction entry and through compiled calls -/

namespace Tests.Gas.Native

open Omegyu Evm Evm.Gas Gas.Precompile Prague.Precompile
open Tests.Gas.Transaction

def abc := "abc".toUTF8
def digest := U256.toBytes 0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
def double := U256.toBytes 0x4f8b42c22dd3729b519ba6f68d2da7cc5b2d606d05daed5ad5128cc03e6c6358

def hashInput : ByteArray :=
  let sig := Examples.DoubleHash.IDoubleHash.hash256.sig
  (Omegyu.Request.method sig (Values.encode sig.params (abc.toList, ()))).data

def hashes : Host := fun a bs =>
  if a ≠ 2 then none
  else if bs = abc then some (.output digest)
  else if bs = digest then some (.output double)
  else none

def output {t : Envelope} (r : Receipt t) : ByteArray :=
  match r.answer.result.visible with
  | .returned bs | .reverted bs => bs
  | .failed _ => .empty

/--
info: hash256(bytes), byte length ≤ 1024, inferred execution bound
(fun bytes =>
  let n := Omegyu.Evm.Gas.words bytes
  let memory : Nat := 15 + n
  { gas := .total (11503 + 15 * n + Omegyu.Evm.Gas.Memory.price memory), memory, stack := 14 })
-/
#guard_msgs in
#gas_bound Examples.DoubleHash.contract Examples.DoubleHash.IDoubleHash.hash256.sig 1024

open Examples.DoubleHash in
/--
info: .method IDoubleHash.hash256.sig 80 (.limits fun bytes =>
  let n := Omegyu.Evm.Gas.words bytes
  let memory : Nat := 15 + n
  { gas := .total (11503 + 15 * n + Omegyu.Evm.Gas.Memory.price memory), memory, stack := 14 })
-/
#guard_msgs in
#gas_equation contract IDoubleHash.hash256.sig for 80

private def providers : Except String Unit := do
  let c := Examples.DoubleHash.contract
  let sig := Examples.DoubleHash.IDoubleHash.hash256.sig
  let build ← c.certifyMethod sig 32
  let witnesses ← c.certifyMethod sig 32 (calls := .precompiles hashes)
  let localOnly ← c.certifyMethod sig 32 (calls := .interpreted)
  let external ← c.certifyMethod sig 32 (calls := .external (reply_bound hashes))
  unless build.quote hashInput == witnesses.quote hashInput &&
      witnesses.program.runtime == localOnly.program.runtime &&
      witnesses.program.creation == external.program.creation do
    throw "provider changed bytecode or a shared tariff"
  unless (localOnly.limit 3).any (·.gas matches .plusCalls _) &&
      (external.limit 3).any (·.gas matches .plusCalls _) do
    throw "assumed a native price without evidence"
  let t := tx (some 2) abc
  let .error (.missing m) := transact Compile.Calls.prague.oracle t {} initial
    | throw "synthesized a missing SHA-256 reply"
  expect "missing native address" (m.target == 2 && m.input == abc) true

def hashTest : Except String Unit := do
  let image ← Compile.compile Examples.DoubleHash.contract
  let d ← Transaction.run initial (tx none image.creation)
  let call := tx (some d.target) hashInput
  let t := { call with tx := { call.tx with precompiles := table.reference hashes } }
  let .ok r := transact Compile.Calls.prague.oracle t {} d.settled | throw "missing registry entry"
  let .ok witness := transact (table.oracle hashes) t {} d.settled | throw "missing SHA-256 witness"
  unless r.usage == witness.usage && output r == output witness do throw "registry changed the call"
  expect "double hash" (output r == double && r.success) true
  let sig := Examples.DoubleHash.IDoubleHash.hash256.sig
  let frozen ← Examples.DoubleHash.contract.certifyMethod sig 1024 Examples.DoubleHash.hashCost
  let header ← Examples.DoubleHash.contract.certifyMethod sig (.exact 80) Examples.DoubleHash.hashCost
  unless (header.limit 79).isNone && (header.limit 81).isNone &&
      header.limit 80 == frozen.limit 80 do throw "header size"
  let inferred ← Examples.DoubleHash.contract.certifyMethod sig 1024
  let fixed := frozen.forCalls (.precompiles hashes)
  unless fixed.quote hashInput == inferred.quote hashInput do throw "provider changed the bound"
  let some bound := inferred.quote hashInput | throw "no SHA-256 bound"
  unless bound == ⟨.total 11566, 16, 14⟩ && decide (bound.Holds 0 r.events) do
    throw "double hash schedule"
  for i in List.range 1025 do
    unless inferred.limit i == frozen.limit i do throw "inferred equation changed"
  unless (inferred.limit 1024).any (·.gas == .total 12128) && (inferred.limit 1025).isNone do
    throw "SHA-256 upper endpoint"
  let partialWord ← Examples.DoubleHash.contract.certifyMethod sig 33
    (fun bytes => .total (if bytes ≤ 32 then 11566 else 11584))
  unless (partialWord.limit 33).isSome && (partialWord.limit 34).isNone do
    throw "last word includes undeclared bytes"
  -- The endpoints fit. Length 17 is one gas below the price of the first word.
  let missed := Examples.DoubleHash.contract.certifyEquations [
    .method sig 33 (.limits fun bytes => .total (if bytes = 17 then 11565 else 11584)) ]
  if missed.isOk then throw "skipped a length inside a word"
  let model := Compile.inspector Examples.DoubleHash.contract image Compile.Calls.prague.replies
  let base := Resources.Route.method Examples.DoubleHash.IDoubleHash.hash256.sig
  for (bytes, spent) in [(0, 132), (3, 144), (32, 144), (33, 156), (1024, 516)] do
    let route := (base.wordEq 4 32).wordEq 36 (BitVec.ofNat 256 bytes)
    let some price := model.infer 1024 route | throw "native analysis inconclusive"
    expect "SHA-256 child gas" price.calls (some spent)
    unless price.totalGas.any (· < 13200) do throw "lost a memory or tariff bound"
    if bytes == 3 then
      expect "memory words" price.memory 16
      expect "operand stack" price.stack 14
      unless decide (price.budget.Holds 0 r.events) do throw "SHA-256 exceeded its bound"
  let .returned ref := (Evm.execute 4000 {} (t.message d.target image.runtime)
    r.entered .unbounded).outcome | throw "reference double hash failed"
  unless ref == output r do throw "funded double hash disagrees"
  unless r.usage.external.map (fun x => (x.target.toNat, x.used)) == [(2, 72), (2, 72)] do
    throw "wrong SHA-256 charges"
  let .error (.missing m) := transact (table.oracle (fun _ _ => some (.output .empty))) t {} d.settled
    | throw "accepted an inconsistent SHA-256 result"
  expect "unresolved input" (m.target == 2 && m.input == abc) true

def root (a : Address) (input : ByteArray) (gas : Nat) : Envelope :=
  let t := tx (some a) input
  { t with gas := t.intrinsic + gas }

def check (a : Address) (input : ByteArray) (grant used : Nat) (ok : Bool)
    (host : Host := fun _ _ => none) : Except String Unit := do
  let t := root a input grant
  let .ok r := transact (table.oracle host) t {} initial | throw s!"missing result at {a.toNat}"
  expect "root charge" (r.gross - t.intrinsic) used
  expect "settled charge" r.gasUsed (max t.calldataFloor (t.intrinsic + used))
  expect "root result" r.success ok
  let input := { t with tx := { t.tx with precompiles := table.reference host } }
  let .ok registered := transact Compile.Calls.prague.oracle input {} initial
    | throw s!"registered precompile missing at {a.toNat}"
  unless r.usage == registered.usage && output r == output registered do
    throw s!"registry changed native result or billing at {a.toNat}"

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def boundary : Except String Unit := do
  check 1 abc 3010 3000 true
  check 2 (zeros 3) 71 71 false
  check 2 abc 72 72 true hashes
  check 3 (zeros 33) 839 839 false
  check 4 (zeros 32) 200 18 true
  check 4 (zeros 1) 17 17 false
  check 5 (wordBytes [0, -1, 0]) 1300 200 true
  check 5 (wordBytes [-1, 1, 1]) 1300 1300 false
  check 6 abc 200 200 false (fun _ _ => some .invalid)
  check 7 abc 5999 5999 false
  check 8 .empty 45001 45000 true
  check 8 abc 49000 49000 false
  check 9 (zeros 212 ++ ⟨#[2]⟩) 1300 1300 false
  check 10 (zeros 192) 60000 60000 false (fun _ _ => some .invalid)
  check 11 abc 500 500 false
  check 18 abc 500 0 true
  let w := initial.installCode target (Tests.Machine.bytesOf
    [.push 0 0, .push 0 0, .push 0 0, .push 0 0, .push 1 4, .gas, .delegatecall, .stop])
  let .ok r := transact (table.oracle) (tx (some target)) {} w | throw "delegate failed"
  unless r.usage.external.map (fun x => (x.target.toNat, x.used)) == [(4, 15)] do
    throw "native dispatch used the storage account"

theorem tariffs (k : Nat) :
    (Stack.nativeCost 2 33 k).map (·.spent) = some (min k 84) ∧
    (Stack.nativeCost 3 33 k).map (·.spent) = some (min k 840) ∧
    (Stack.nativeCost 4 33 k).map (·.spent) = some (min k 21) ∧
    (Stack.nativeCost 6 33 k).map (·.spent) = some k ∧
    (Stack.nativeCost 10 192 k).map (·.spent) = some k ∧
    (Stack.nativeCost 11 256 k).map (·.output) = some 128 ∧
    (Stack.nativeCost 17 128 k).map (·.output) = some 256 ∧
    (Stack.nativeCost 18 33 k).isNone := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace Requests

open Omegyu.Dsl

def pair : Method .unit := .returning "same" [] .bool do
  let (first, _) ← staticCall (.const 4) (.const []) (.request 15)
  let (second, _) ← staticCall (.const 4) (.const []) (.request 14)
  return first == second

def probe (name : String) (gas : CallGas) : Method .unit := .returning name [] .bool do
  rawCall (.const 4) (.const []) (gas := gas)

def delegated : Method .unit := .returning "delegated" [] .bool (do
  delegateCall (.const 4) (.const []) (.request 14)) (payable := true)

def paid : Method .unit := .returning "paid" [] .bool (do
  rawCall (.const 4) (.const []) (.const 1) (.request 0)) (payable := true)

/-- The source distinguishes two requests even when target, input,
and source state are identical. The fee comes from the Prague table. -/
theorem distinct (s : State) (host : Host) :
    pair.call () (Check.context {} 21 20 0 { precompiles := table.reference host }) s =
      .ok (false, s) := by
  let ctx := Check.context {} 21 20 0 { precompiles := table.reference host }
  let empty : Omegyu.World := {}
  have base (n : Nat) : (empty.oracle (n + 1)).staticCall = empty.staticCall := by
    rw [Omegyu.World.oracle]
    exact Omegyu.World.inspect_external (empty.oracle n true) _
  have same : ctx.oracle.staticCall = empty.staticCall := base 1023
  have ctxEq : ctx = {ctx with oracle := {ctx.oracle with staticCall := empty.staticCall}} := by
    rw [← same]
  change pair.call () ctx s = _
  rw [ctxEq]
  rfl

/-- The grant may be smaller than the cap. A matching rejection
requires no size premise or host answer. -/
theorem short (rule : Rule) (g : Nat) (le : g ≤ 14) :
    (Quote.charge 15 rule).Covered (some 14) g := by
  simp only [Quote.Covered, Option.getD_some]
  omega

def contract : Contract := (Module.ofMethods [pair, probe "low" (.request 14),
    probe "exact" (.request 15), probe "uncapped" .all, delegated, paid]).deployed "Requests"

def thresholds : Except String Unit := do
  let image ← Compile.compile contract
  let d ← Transaction.run initial (tx none image.creation)
  unless d.success do throw "request probe deployment failed"
  let net ← (Check.Net.new.fund sender 1).deploy contract sender d.target ()
  let compare (m : Method .unit) (value result : U256) (usage : List Nat) :
      Except String Unit := do
    let call := tx (some d.target) (selectorBytes m.name m.params)
    let t := { call with value, tx := { call.tx with precompiles := table.reference hashes } }
    let (_, ended) ← net.send sender d.target m.sig [] value t.tx
    expect s!"{m.name} in source, IR and reference bytecode" ended (.returned (wordBytes [result]))
    let .ok r := transact (table.oracle hashes) t {} d.settled | throw "missing metered reply"
    expect s!"{m.name} in metered bytecode" (r.success && output r == wordBytes [result]) true
    expect s!"{m.name} child gas" (r.usage.external.map (·.used)) usage
  compare pair 0 0 [15, 14]
  compare (probe "low" (.request 14)) 0 0 [14]
  compare (probe "exact" (.request 15)) 0 1 [15]
  compare (probe "uncapped" .all) 0 1 [15]
  compare delegated 1 0 [14]
  compare paid 1 1 [15]

end Requests

def tests : List Test := [
  ⟨"gas: compiled native requests preserve caps and value stipends", Requests.thresholds⟩,
  ⟨"gas: Prague default and custom providers", providers⟩,
  ⟨"gas: native grant, rejection, fork and delegate boundaries", boundary⟩,
  ⟨"gas: compiled DoubleHash prices both hashes", hashTest⟩ ]

end Tests.Gas.Native
