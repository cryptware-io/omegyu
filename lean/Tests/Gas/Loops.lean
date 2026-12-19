import Omegyu.Dsl.Budgets
import Omegyu.Dsl.Deriving.Interface
import Tests.Gas.Transaction
import Tests.Recursive

/-! # Bounds for loops over numbers and ABI arrays -/

namespace Tests.Gas.Loops

open Omegyu Dsl Evm.Gas

structure ILoops where
  sum (n : U256) : View U256
  total (xs : Array U256) : View U256
  deriving Interface

def impl : ILoops.Impl where
  sum n := forRange n 0 fun i acc => pure (acc + i)
  total xs := forRange xs.count 0 fun i acc => pure (acc + xs.item i)

def contract := impl.module.deployed "Loops"

def counted (n : U256) : Resources.Route :=
  (Resources.Route.method ILoops.sum.sig).wordAtMost 4 n

/-- The ABI pointer at byte 4 is relative to the end of the selector.
For a single dynamic argument, the length then starts at byte 36. -/
def array (n : U256) : Resources.Route :=
  ((Resources.Route.method ILoops.total.sig).wordEq 4 32).wordAtMost 36 n

def input (xs : List U256) : ByteArray :=
  let sig := ILoops.total.sig
  (Omegyu.Request.method sig (Values.encode sig.params (xs, ()))).data

def check : Except String Unit := do
  let p ← Compile.compile contract
  let d ← Transaction.run Transaction.initial (Transaction.tx none p.creation)
  let model := Compile.inspector contract p .interpreted
  unless (model.infer 200 (.method ILoops.sum.sig)).isNone &&
      (model.infer 200 (.method ILoops.total.sig)).isNone do
    throw "unrestricted loop accepted"
  for n in [0, 1, 3, 10] do
    let bound := BitVec.ofNat 256 n
    let some a := model.infer 600 (counted bound) | throw "inconclusive counted loop"
    let some b := model.infer 600 (array bound) | throw "inconclusive dynamic loop"
    expect "counted work" a.work (128 + 80 * n)
    expect "array work" b.work (287 + 96 * n)
    expect "array allocation" b.memory (4 + n)
    let data := input (List.replicate n 7)
    let t := Transaction.tx (some d.target) data
    let r ← Transaction.run d.settled t
    unless r.success && decide (b.budget.Holds 0 r.events) do throw "array exceeded its bound"
    let malformed := Transaction.tx (some d.target) (data.extract 0 67)
    let failed ← Transaction.run d.settled malformed
    unless !failed.success && decide (b.budget.Holds 0 failed.events) do
      throw "malformed argument exceeded its bound"
  let overflow ← Transaction.run d.settled (Transaction.tx (some d.target) (input [-1, 1]))
  let some cap := model.infer 600 (array 2) | throw "missing two-element bound"
  unless !overflow.success && decide (cap.budget.Holds 0 overflow.events) do
    throw "overflow revert exceeded its bound"

/--
info: total(uint256[]), count ≤ 10, inferred execution bound
(fun n =>
  let memory : Nat := 4 + n
  { gas := .total (287 + 96 * n + Omegyu.Evm.Gas.Memory.price memory), memory, stack := 7 })
-/
#guard_msgs in
#gas_bound contract ILoops.total.sig 10

def frozen := certify_method contract ILoops.total.sig 10
  (fun n =>
    let memory : Nat := 4 + n
    { gas := .total (287 + 96 * n + Omegyu.Evm.Gas.Memory.price memory), memory, stack := 7 })

/--
error: At size 1, total(uint256[]): cannot certify resource limits
  declared: gas 397 total, memory 5, stack 7
  inferred: gas 398 total, 398 local, memory 5, stack 7
-/
#guard_msgs in
example := certify_method contract ILoops.total.sig 10 (.linear 299 98)

private def schedules : Except String Unit := do
  let numbers ← contract.certifyMethod ILoops.sum.sig 10 (.linear 131 80)
  let items ← contract.certifyMethod ILoops.total.sig 10
  let kept ← frozen
  for n in List.range 11 do
    let data := input (List.replicate n 7)
    let arg := (Omegyu.Request.method ILoops.sum.sig [BitVec.ofNat 256 n]).data
    unless numbers.quote arg == some ⟨.total (131 + 80 * n), 1, 6⟩ &&
        items.quote data == some ⟨.total (299 + 99 * n), 4 + n, 7⟩ &&
        kept.quote data == items.quote data do throw "size-dependent limits"
  let badHead := (Omegyu.Request.method ILoops.total.sig [64, 0, 1, 7]).data
  for bad in [badHead, input (List.replicate 11 7), .empty,
      (Omegyu.Request.method ILoops.sum.sig [0]).data] do
    unless (items.quote bad).isNone do throw "formula outside its declared range"
  unless (items.limit 11).isNone && items.capacity (input [7]) do throw "conditional capacity"
  if (contract.certifyMethod ILoops.total.sig (2^256 : Nat)).isOk then
    throw "unbounded enumeration"
  let sig : Sig := { name := "pair", params := [.u256, .bytes, .bytes] }
  if (Resources.Parameter.auto.resolve sig).isOk ||
      ((Resources.Parameter.argument 2).resolve sig).isOk then
    throw "ambiguous dynamic argument"
  let m ← (Resources.Parameter.argument 1).resolve sig
  unless m == { offset := 100, pointers := [(36, 96)], units := .words } do
    throw "wrong ABI offsets"

/-- The same compiler result covers any argument with no maximum size.
A missing estimate must never act as evidence of sufficient funding. -/
def equations : Except String Unit := do
  let q ← contract.build .interpreted (fuel := 600)
  let create := Transaction.tx none q.program.creation
  let d ← Transaction.run Transaction.initial create
  let creation ← q.charges create {} Transaction.initial
  expect "installation gas" (creation.gas create) d.gasUsed
  let fixed ← q.toCompilation.certifyMethod ILoops.total.sig (.exact 4) (regions := 1)
  unless fixed.allocations && (fixed.limit 4).isSome && (fixed.limit 3).isNone do
    throw "exact allocation domain"
  let equation := fun n => q.method ILoops.sum.sig (n, ())
  for n in [0, 1, 4, 12] do
    let .inspected a := equation (BitVec.ofNat 256 n) | throw "missing argument forecast"
    let data := (Omegyu.Request.method ILoops.sum.sig [BitVec.ofNat 256 n]).data
    expect "linear execution cost" a.localGas (131 + 80 * n)
    let t := Transaction.tx (some d.target) data
    let r ← Transaction.run d.settled t
    let actual ← q.charges t {} d.settled
    let f := q.forecast data
    unless actual.gas t == r.gasUsed && Resources.gasFloor t ≤ r.gasUsed &&
        r.gasUsed ≤ f.ceiling t 0 && decide ((f.budget t.budget).Holds 0 r.events) do
      throw "price outside interval"
  let shallow := q.toCompilation.inspect .interpreted 0
  let data := input (List.replicate 4 7)
  let t := Transaction.tx (some d.target) data
  let r ← Transaction.run d.settled t
  let .metered := shallow.forecast data | throw "failed analysis supplied a funding proof"
  let terms ← shallow.charges t {} d.settled
  unless terms.gas t == r.gasUsed && (shallow.forecast data).ceiling t 0 == t.gas do
    throw "metered price"
  if (q.charges t {} Transaction.initial).isOk then throw "priced a different contract"
  if (q.charges { t with gas := 0 } {} d.settled).isOk then throw "priced a rejected envelope"
  for payload in [input [-1, 1], data.extract 0 67, .empty, ⟨#[1, 2, 3, 4]⟩] do
    let rejected := { t with data := payload }
    let failed ← Transaction.run d.settled rejected
    let terms ← q.charges rejected {} d.settled
    unless !failed.success && terms.gas rejected == failed.gasUsed &&
        failed.gasUsed ≤ (q.forecast payload).ceiling rejected failed.otherGas do
      throw "failed call outside forecast"
  let loop := Transaction.tx (some d.target) (Omegyu.Request.method ILoops.sum.sig [12]).data
  let outOfGas := { loop with gas := max (loop.intrinsic + 1) (Evm.Fork.prague.fees.floor loop) }
  let failed ← Transaction.run d.settled outOfGas
  let terms ← q.charges outOfGas {} d.settled
  unless !failed.success && terms.gas outOfGas == outOfGas.gas do throw "missing exhaustion charge"

namespace Multi

structure IRequest where
  process (message proof : Bytes) (count : U256) : View U256
  deriving Interface

def impl : IRequest.Impl where
  process message proof count := forRange count (message.length + proof.length)
    fun i n => pure (n + i)

def contract := impl.module.deployed "Many"
def sig := IRequest.process.sig


/--
info: process(bytes,bytes,uint256), sizes [≤ 64, ≤ 64, ≤ 2], 27 regions, inferred execution bound
(fun messageBytes proofBytes count =>
  let messageWords := Omegyu.Evm.Gas.words messageBytes
  let proofWords := Omegyu.Evm.Gas.words proofBytes
  let memory : Nat := 5 + messageWords + proofWords
  { gas := .total (613 + 3 * messageWords + 3 * proofWords + 78 * count + Omegyu.Evm.Gas.Memory.price memory), memory, stack := 11 })
-/
#guard_msgs in
#gas_bound contract sig (.args [64, 64, 2]) (points := 0)

def processCost (messageBytes proofBytes count : Nat) : Resources.Limits :=
  let words := Evm.Gas.words messageBytes + Evm.Gas.words proofBytes
  let memory := 5 + words
  { gas := .total (613 + 3 * words + 78 * count + Memory.price memory),
    memory, stack := 11 }

def certified := certify_equations contract [
  .method IRequest.process.sig (.args [64, 64, 2]) (.limits processCost) ]

/-- The second length is read after the padded first message, for all
payloads in the domain. The last count still comes from the static head. -/
theorem quote_inputs {calls : Compile.Calls} {fuel : Nat} {share : Bool}
    {scale : (Resources.Bounds.args [64, 64, 2]).Scaling}
    (build : Compile.Symbolic contract sig (.args [64, 64, 2]) scale .auto calls fuel share)
    (message proof : List UInt8) (n : Nat)
    (hm : message.length ≤ 64) (hp : proof.length ≤ 64) (hn : n ≤ 2) :
    let args : Values sig.params := (message, proof, BitVec.ofNat 256 n, ())
    build.quote (Omegyu.Request.method sig (Values.encode sig.params args)).data =
      some (build.atSize message.length proof.length n) := by
  let args : Values sig.params := (message, proof, BitVec.ofNat 256 n, ())
  let sizes := Resources.Bounds.args [64, 64, 2]
  let layout := (Resources.Layout.derive sig sizes .auto).toOption.get (by rfl)
  have wire : Values.encode sig.params args =
      96 :: BitVec.ofNat 256 (32 * (4 + Evm.Gas.words message.length)) ::
      BitVec.ofNat 256 n :: BitVec.ofNat 256 message.length ::
      (Bytes.pack message ++ BitVec.ofNat 256 proof.length :: Bytes.pack proof) := by
    change Values.encode [.bytes, .bytes, .u256] (message, proof, BitVec.ofNat 256 n, ()) = _
    simp [Values.encode, Values.heads, Values.tails, Ty.dynamic, Ty.abi, Ty.encode,
      Values.headSize, Ty.headSize, Ty.size, Ty.u256, Evm.Gas.words]
    exact ⟨congrArg (BitVec.ofNat 256) (by omega), rfl⟩
  have same : Resources.Cell.totals sizes.arity [(0, message.length), (1, proof.length), (2, n)] =
      [message.length, proof.length, n] := by
    change Resources.Cell.totals 3 _ = _
    simp [Resources.Cell.totals, List.range_succ]
  change _ = some (build.atSizes [message.length, proof.length, n])
  rw [← same]
  refine build.quote_inputs args (layout := layout)
    (xs := [(0, message.length), (1, proof.length), (2, n)]) rfl ?_ ?_
  · rw [wire]
    have atProof : (Bytes.pack message ++ BitVec.ofNat 256 proof.length ::
        Bytes.pack proof)[Evm.Gas.words message.length]? = some (BitVec.ofNat 256 proof.length) := by
      rw [List.getElem?_append_right (by simp [Evm.Gas.words]), Bytes.length_pack]
      simp [Evm.Gas.words]
    have atCount : Resources.Measure.WordAt
        (Values.encode sig.params args) 68 (BitVec.ofNat 256 n) := by
      rw [wire]
      exact ⟨rfl, rfl⟩
    rw [wire] at atCount
    have cases : Evm.Gas.words message.length = 0 ∨ Evm.Gas.words message.length = 1 ∨
        Evm.Gas.words message.length = 2 := by unfold Evm.Gas.words; omega
    refine ⟨⟨rfl, rfl⟩, Resources.Walk.Encodes.read
      (k := Evm.Gas.words message.length) ⟨rfl, rfl⟩ (by omega) ⟨Nat.zero_le _, hm⟩ rfl ?_⟩
    generalize hw : Evm.Gas.words message.length = k at *
    rcases cases with rfl | rfl | rfl <;>
      exact ⟨⟨rfl, rfl⟩, rfl, ⟨rfl, atProof⟩, by omega, ⟨Nat.zero_le _, hp⟩, rfl, atCount, by omega,
        ⟨Nat.zero_le _, hn⟩, rfl⟩
  · rw [wire, Omegyu.Request.data, ByteArray.size_append, size_selectorBytes, size_wordBytes]
    simp only [List.length_cons, List.length_append, Bytes.length_pack]
    omega

def input (m p n : Nat) : ByteArray :=
  let args : Values sig.params :=
    (List.replicate m 1, List.replicate p 2, BitVec.ofNat 256 n, ())
  (Omegyu.Request.method sig (Values.encode sig.params args)).data

def check : Except String Unit := do
  let a ← contract.certifyMethod sig (.args [64, 64, 2]) (points := 0)
  let b ← contract.certifyMethod sig (.args [64, 64, 2]) processCost
  expect "regions" a.cells.length 27
  let d ← Transaction.run Transaction.initial (Transaction.tx none a.program.creation)
  for (m, p, n) in [(0, 0, 0), (1, 33, 1), (32, 32, 0), (33, 0, 2), (64, 64, 2)] do
    let data := input m p n
    let some bound := a.quote data | throw "missing size combination"
    let r ← Transaction.run d.settled (Transaction.tx (some d.target) data)
    unless r.success && decide (bound.Holds 0 r.events) && b.limit m p n == some bound &&
        b.quote data == some bound do throw "multiple inputs exceeded the schedule"
  let exact ← contract.certifyMethod sig (.args [.exact 33, .between 2 35, .exact 2])
    (regions := 2) (points := 0)
  expect "two word regions" exact.cells.length 2
  let ranges ← contract.certifyMethod sig (.args [.between 33 65, .between 2 35, .between 2 5])
    (regions := 16) (points := 0)
  for (m, p, n) in [(33, 2, 2), (64, 32, 3), (65, 35, 5)] do
    let memory := 5 + Evm.Gas.words m + Evm.Gas.words p
    let work := 613 + 3 * Evm.Gas.words m + 3 * Evm.Gas.words p + 78 * n
    unless ranges.limit m p n == some ⟨.total (work + Memory.price memory), memory, 11⟩ do
      throw "nonzero origins lost the size dependence"
  for (m, p, n) in [(33, 2, 2), (33, 35, 2), (33, 1, 2), (33, 36, 2),
      (34, 32, 2), (32, 32, 2), (33, 32, 1)] do
    let expected := if m = 33 ∧ 2 ≤ p ∧ p ≤ 35 ∧ n = 2 then some (exact.atSize m p n) else none
    unless exact.limit m p n == expected && exact.quote (input m p n) == expected do
      throw "incorrect byte or loop bound"
  if (contract.certifyMethod sig (.args [.between 3 2, 2, 1])).isOk then
    throw "empty range accepted"
  let shifted := (Omegyu.Request.method sig [96, 128, 0, 33, 0, 0, 0]).data
  for bad in [input 65 0 0, input 0 65 0, input 0 0 3, shifted] do
    unless (a.quote bad).isNone do throw "invalid length, count or pointer"
  unless (a.limit 64 65 1).isNone do throw "maximum ignored"
  let tight := contract.certifyMethod sig (.args [32, 32, 1]) (fun x y n =>
    .total (if x = 17 && y = 19 && n = 1 then 717 else 1000))
  let .error msg := tight | throw "missed a single interior failure"
  unless msg.startsWith "At size [17, 19, 1]," do throw msg
  if (contract.certifyMethod sig (.args [64, 64, 2]) (regions := 26)).isOk ||
      (contract.certifyMethod sig (.args [64, 64, 2]) (fun _ _ _ => .total 1000)
        (points := 12674)).isOk then throw "search limit ignored"

private def observe (layout : Resources.Layout) (s : Sig) (data : ByteArray) :
    Option (List Nat) :=
  let cell := layout.walk.locate data
  letI := (cell.route s).decideSelects data
  if (cell.route s).Selects data then some (cell.point layout.units.length data) else none

/-- Field bounds follow the wire structure. Repeated contributions
are summed, and the next argument begins after the entire array. -/
def nested : Except String Unit := do
  let s : Sig := { name := "nested", params := [.tuple [.bool, .array .bytes], .bytes] }
  let bounds := Resources.Bounds.args [.fields [.skip, .each 2 33], 8]
  let layout ← Resources.Layout.derive s bounds .auto
  let _ ← layout.walk.cover 32
  let wire := fun (xs : List (List UInt8)) =>
    (Omegyu.Request.method s (Values.encode s.params ((true, xs, ()), [7, 8], ()))).data
  for xs in [[], [[1]], [[2, 3], List.replicate 33 4]] do
    unless observe layout s (wire xs) == some [xs.length, xs.flatten.length, 2] do
      throw "nested offsets or aggregate byte length"
  let fixed ← Resources.Layout.derive s
    (.args [.fields [.skip, .each (.exact 2) (.exact 33)], .exact 2]) .auto
  let _ ← fixed.walk.cover 1
  let bytes := fun n => List.replicate n (0 : UInt8)
  unless observe fixed s (wire [bytes 33, bytes 33]) == some [2, 66, 2] &&
      (observe fixed s (wire [bytes 32, bytes 34])).isNone do
    throw "nested fixed sizes"
  let bad := wire [List.replicate 34 0, []]
  if (observe layout s bad).isSome then throw "per-element bound replaced with a total"
  let choice : Sig := { name := "choice", params := [.sum [.string, .u256], .vector .bytes 2] }
  let domain ← Resources.Layout.derive choice (.args [.fields [32, 1], .fields [32, 33]]) .auto
  let _ ← domain.walk.cover 24
  let pair : (Ty.vector .bytes 2).denote := ⟨[[3], List.replicate 33 4], rfl⟩
  for (arg, expected) in [(Sum.inl [1, 2], [2, 0, 1, 33]), (Sum.inr 1, [0, 1, 1, 33])] do
    let data := (Omegyu.Request.method choice (Values.encode choice.params (arg, pair, ()))).data
    unless observe domain choice data == some expected do throw "sum tag or fixed vector offset"
  for invalid in [Resources.Bounds.args [.skip, 2], .args [8], .args [.each 2 3, 4],
      .args [.fields [.skip, 2], 8], .args [.skip, .skip]] do
    if let .ok plan := Resources.Layout.derive s invalid .auto then
      if (plan.walk.cover 32).isOk then throw "accepted an underspecified ABI layout"

end Multi

namespace Trees

open Tests.Recursive

def method : Method .unit := Method.view "sumInput" [Tree] .u128 sumInput
def program := (Module.ofMethods [method]).deployed "Tree"

def check : Except String Unit := do
  let build ← program.certifyMethod method.sig 5 (fuel := 2400)
  let compiled := build.program
  let d ← Transaction.run Transaction.initial (Transaction.tx none compiled.creation)
  let data := Tests.Recursive.input method.name (toVal sample)
  let r ← Transaction.run d.settled (Transaction.tx (some d.target) data)
  let some bound := build.quote data | throw "missing five-node bound"
  unless decide (bound.Holds 0 r.events) && (build.limit 6).isNone do
    throw "recursive size equation"
  let route := ((Resources.Route.method method.sig).wordEq 4 32).wordEq 36 5
  let some a := (Compile.inspector program compiled .interpreted).infer 2400 route
    | throw "inconclusive recursive fold"
  expect "maximum words for five nodes" a.memory 45
  expect "bounded index stack" a.stack 20
  unless r.success && decide (a.budget.Holds 0 r.events) do throw "tree exceeded its bound"

end Trees

def tests : List Test := [
  ⟨"gas: conditional numeric and array loops", check⟩,
  ⟨"gas: inferred and frozen size formulas", schedules⟩,
  ⟨"gas: total gas equations", equations⟩,
  ⟨"gas: independent lengths and a count", Multi.check⟩,
  ⟨"gas: nested ABI size domains", Multi.nested⟩,
  ⟨"gas: comparisons bound recursive node references", Trees.check⟩ ]

end Tests.Gas.Loops
