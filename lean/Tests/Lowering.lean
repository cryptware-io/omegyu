import Omegyu.Compile.Law.Sound.Lowered
import Omegyu.Std.ERC.Token
import Examples.Access.ManagedToken
import Examples.Assets.Wrapped
import Tests.Flow
import Tests.Storage
import Tests.Abi
import Tests.Sum
import Tests.Tuple
import Tests.Stored
import Tests.Topics
import Tests.Wide

/-!
# Lowering tokens, wrapped ether and methods with nested inputs and results

The proofs instantiate the same universal lowering theorems for both
optimiser settings. No per-contract syntax check is needed.
-/

namespace Tests.Lowering

open Omegyu

/-! ## A Lean handler that changes its syntax

Changing a constant panic into a choice between two codes based on the
variable type still gives a well-typed method. No contract can install
that mutation, even with a handwritten uniformity proof.

On copies of `UniformBodies`, replacing the constructor or receiver
obligation with `True` or checking only `entries.tail` broke the respective
proof that the installed body is uniform. The unchanged copy passed. -/

private noncomputable def divergent {V : Ty → Type} {ι : Operand} : Stmt V ι .unit := by
  classical
  exact if Nonempty (V .unit) then .panic 1 else .panic 2

private noncomputable def inconsistent {ι : Operand} : Method ι :=
  { name := "inconsistent", params := [], body := divergent }

example (C : Contract) (installed : inconsistent ∈ C.methods) : False := by
  fail_if_success have : (inconsistent (ι := .unit)).Uniform := by uniform_proof
  have same : Stmt.Related [] (divergent (V := fun _ => Unit) (ι := C.immutables))
      (divergent (V := fun _ => Empty)) :=
    C.uniform.methods.mem inconsistent installed (fun _ => Unit) (fun _ => Empty)
  simp only [divergent, ite_eq_left (inferInstance : Nonempty Unit),
    ite_eq_right (show ¬Nonempty Empty from fun ⟨e⟩ => nomatch e)] at same
  have impossible {ι : Operand} {τ : Ty} : Stmt.Related (ι := ι) (τ := τ) (V₁ := fun _ => Unit)
      (V₂ := fun _ => Empty) [] (.panic 1) (.panic 2) → False := by
    intro h
    cases h
  exact impossible same

/-- Knowing the shared indices must never identify different keys,
regions or projections. Each pair has the same leaf type. -/
private def columns (V : Ty → Type) (region : Region) (key : U256) :
    Ref V (.prod (.value .u64) (.value .u64)) :=
  let r : Ref V (.map .u256 (.prod (.value .u64) (.value .u64))) := .root "rows" region
  r.get (.const key)

example (V W : Ty → Type) :
    Ref.Related [] (columns V .persistent 1).fst (columns W .persistent 1).fst := by
  fail_if_success
    have : Ref.Related [] (columns V .persistent 1).fst (columns W .persistent 2).fst := by
      uniform_proof
  fail_if_success
    have : Ref.Related [] (columns V .persistent 1).fst (columns W .transient 1).fst := by
      uniform_proof
  fail_if_success
    have : Ref.Related [] (columns V .persistent 1).fst (columns W .persistent 1).snd := by
      uniform_proof
  uniform_proof

-- Abstract handlers can pass explicit evidence when reduction gets stuck.
example (C : Contract) : Contract :=
  { name := C.name, ctorParams := C.ctorParams, immutables := C.immutables, fixed := C.fixed,
    ctor := C.ctor, layout := C.layout,
    methods := C.methods, receive := C.receive, placed := C.placed,
    uniform := C.uniform, ownership := C.ownership }

/-! ## The plain token -/

open Compile.Sim in
/-- The token's runtime code does what the token does. -/
theorem token_runtime_sound : RuntimeSound Omegyu.Std.Token.contract :=
  runtime_sound _

open Compile.Sim in
/-- The token's runtime code leaves the cells above its scratch memory
alone. -/
theorem token_runtime_avoids : RuntimeAvoids Omegyu.Std.Token.contract :=
  runtime_avoids _

open Compile.Sim in
/-- What `Compile.lowered` returns for the token's runtime code, optimised,
does what the token does and leaves the cells alone. -/
theorem token_lowered_sound : LoweredSound Omegyu.Std.Token.contract :=
  Compile.runtime_lowered _

open Compile.Sim in
/-- The token's creation code deploys as the token does. -/
theorem token_creation_sound : CreationSound Omegyu.Std.Token.contract :=
  creation_sound _

open Compile.Sim in
/-- The token's creation code leaves the cells above its scratch memory
alone. -/
theorem token_creation_avoids : CreationAvoids Omegyu.Std.Token.contract :=
  creation_avoids _

open Compile.Sim in
/-- What `Compile.lowered` returns for the token's creation code, optimised,
deploys as the token does and leaves the cells alone. -/
theorem token_lowered_creation_sound : LoweredCreationSound Omegyu.Std.Token.contract :=
  Compile.creation_lowered _

/-! ## The managed token -/

open Compile.Sim in
/-- What `Compile.lowered` returns for the managed token's runtime code,
optimised, does what the token does and leaves the cells alone. -/
theorem managed_lowered_sound : LoweredSound Examples.ManagedToken.contract :=
  Compile.runtime_lowered _

open Compile.Sim in
/-- What `Compile.lowered` returns for the managed token's creation code,
optimised, deploys as the token does and leaves the cells alone. -/
theorem managed_lowered_creation_sound :
    LoweredCreationSound Examples.ManagedToken.contract :=
  Compile.creation_lowered _

/-! ## Wrapped ether, with a payable receiver and a withdrawal -/

open Compile.Sim

theorem wrapped_lowered_sound : LoweredSound Examples.Wrapped.contract :=
  Compile.runtime_lowered _

/-! ## Branches and short-circuit Boolean operations -/

theorem flow_lowered_sound : LoweredSound Flow.contract :=
  Compile.runtime_lowered _

/-! ## A nested dynamic parameter captured across a branch and a loop -/

namespace Dynamic

open Omegyu.Dsl

abbrev Input : Ty := .tuple [.array .string, .u256]

def accumulate : Method .unit :=
  .view "accumulate" [Input, .u256] .u256 fun input n => do
    let saved ← val input
    let start ← branch (τ := .u256) (n == 0) (do return 0) (do return 1)
    forRange n start fun _ acc => do
      return acc + saved.get (.there .here)

/-- Carry a tuple containing a pointer through an array update, a join
and a loop. Returning the whole tuple observes both the pointer and the number. -/
def replace : Method .unit :=
  .view "replace" [.vector Input 2, .u256, Input, .u256] Input fun entries i value j => do
    let changed ← val (entries.update i value)
    let picked ← branch (j == 0) (do return changed.index 0) (do return changed.index j)
    let result ← forRange j picked fun _ acc => do
      return acc.set (.there .here) (acc.get (.there .here) + 1)
    return result

/-- An element of zero words still needs a bounds check. -/
def emptyItem : Method .unit :=
  .view "emptyItem" [.array .unit, .u256] .unit fun xs i => pure (xs.item i)

def byteCount : Method .unit :=
  .view "byteCount" [.array .string, .u256] .u256 fun xs i =>
    pure (xs.item i).toBytes.length

def text : Method .unit := .view "asText" [.bytes] .string fun bs => pure bs.toText

def two : Method .unit :=
  .view "two" [.array .string] (.vector .string 2) fun xs => pure (xs.toVector 2)

-- The decoder bounds zero-word counts by the available word count.
-- Extra input words let the handler see and reject the wrong length.
example : (Values.decode [.array .unit] [32, 3]).isSome = false := by decide +kernel
example : (Values.decode [.array .unit] [32, 3, 0]).isSome = true := by decide +kernel

def twoEmpty : Method .unit :=
  .view "twoEmpty" [.array .unit] (.vector .unit 2) fun xs => pure (xs.toVector 2)

def unitAppend : Method .unit :=
  .view "unitAppend" [.array .unit] (.array .unit) fun xs => pure (xs.push (.const ()))

def fromPair : Method .unit :=
  .view "fromPair" [.vector .string 2] (.array .string) fun xs => pure xs.toArray

def fromEmpty : Method .unit :=
  .view "fromEmpty" [.vector .unit 2] (.array .unit) fun xs => pure xs.toArray

/-- Pass the same pointer twice, then append a byte literal. -/
def twice : Method .unit :=
  .view "twice" [.bytes] .bytes fun x => pure ((x ++ x) ++ (.const [0, 255] : Expr _ .bytes))

def contract : Contract :=
  let methods := Module.ofMethods [accumulate, replace, Abi.Method.echo, Abi.Method.echoAll,
    Abi.Method.nest, Abi.Method.total, Abi.Method.pick, Abi.Method.pairs, emptyItem, byteCount,
    text, Abi.Method.hash, two, twoEmpty, unitAppend, fromPair, fromEmpty,
    Abi.Method.append, Abi.Method.appendName, Abi.Method.name, Abi.Method.join, twice]
  let ctor : Action [Input] Unit := fun input => do
    let saved ← val input
    requireElse ((saved.get (.there .here)) != 0) (panicWith 0x11)
  methods.deployed "Dynamic" ctor

theorem lowered : LoweredSound contract :=
  Compile.runtime_lowered _

theorem created : LoweredCreationSound contract :=
  Compile.creation_lowered _

/-- The lowering proof works even beyond the old bound of 2^64 leaves.
No large list is constructed to check this contract. -/
def oversized : Contract :=
  let replace : Method .unit := Method.view "replace" [.vector .u256 (2 ^ 64), .u256, .u256] .u256
    fun xs i x => pure ((xs.update i x).index i)
  (Module.ofMethods [replace]).deployed "Oversized"

theorem oversized_lowered : LoweredSound oversized :=
  Compile.runtime_lowered _

end Dynamic

/-! ## The same multiword payload in a call, an error and an event -/

namespace Payload

open Omegyu.Dsl

abbrev Pair : Ty := .tuple [.u256, .vector .u256 2]

def query (payload : Ty) : Sig :=
  { name := "accepts", params := [payload], result := .bool, mutability := .view }

def refused (payload : Ty) : ErrorDecl := { name := "Refused", params := [.address, payload] }

def accepted (payload : Ty) : EventDecl :=
  { name := "Accepted", params := [payload, .address, payload], indexed := [false, true] }

def submit (name : String) (payload : Ty) : Method .unit :=
  .procedure name [.address, payload] fun target x => do
    let ok ← Code.stmt (.call target (query payload) .none (x, ()))
    require ok else revertWith (refused payload) (target, x, ())
    emitEvent (accepted payload) (x, target, x, ())

def contract : Contract :=
  (Module.ofMethods [submit "submit" Pair, submit "send" Dynamic.Input]).deployed "Payload"

theorem lowered : LoweredSound contract :=
  Compile.runtime_lowered _

theorem zero_width_lowered : LoweredSound Abi.ZeroWidth.contract :=
  Compile.runtime_lowered _

end Payload

/-! ## Indexed strings, byte strings, static sums, tuples and fixed arrays -/

namespace Topics

open Omegyu.Dsl

theorem notes_lowered : LoweredSound Abi.notes :=
  Compile.runtime_lowered _

def recordTopics : Method .unit :=
  .procedure "recordTopics" [Sum.Figure, Sum.Side, .bytes] fun f side data => do
    Sum.Event.emit (.Figured f side)
    emitEvent { name := "Marked", params := [.bytes, Sum.Side, .bytes], indexed := [true, true] }
      (data, side, data, ())

def contract : Contract :=
  (Module.ofMethods [Tuple.Method.move, recordTopics]).deployed "Topics"

theorem lowered : LoweredSound contract :=
  Compile.runtime_lowered _

theorem nested_lowered : LoweredSound Tests.Topics.contract :=
  Compile.runtime_lowered _

end Topics

/-! ## Dynamic mapping keys in both regions -/

namespace Keys

open Omegyu.Dsl

def scratch : StoreOf Stored.State := Store.root _ .transient

/-- A caller sets a marker for a later call in this transaction.
A zero marker clears it. -/
def mark : Method .unit := .procedure "mark" [Stored.Batch, .u256] fun b v => do
  scratch.byBatch[b] ≔ v

def marked : Method .unit := .view "marked" [Stored.Batch] .u256 fun b => scratch.byBatch[b].load

open Stored.Method in
def contract : Contract :=
  (Module.ofMethods [putName, ofName, putList, ofList, putProfile, ofProfile, putBatch, ofBatch,
    ofUnits, mark, marked]).deployed "Keys"

theorem lowered : LoweredSound contract :=
  Compile.runtime_lowered _

end Keys

/-! ## A static tuple reply and a call expecting no return words -/

namespace Replies

open Omegyu.Dsl

abbrev Pair : Ty := .tuple [.bool, .vector .u256 2]

def getPair : Sig :=
  { name := "getPair", params := [.u256], result := Pair, mutability := .view }

def sendPair : Sig := { name := "sendPair", params := [Pair] }

def forward : Method .unit :=
  .procedure "forward" [.address, .address, .u256] fun src dst i => do
    let pair ← Code.stmt (.call src getPair .none (i, ()))
    Code.discard (.call dst sendPair .none (pair, ()))

def contract : Contract := (Module.ofMethods [forward]).deployed "Forward"

theorem lowered : LoweredSound contract :=
  Compile.runtime_lowered _

end Replies

/-! ## A nested reply retained across a second external call -/

namespace DynamicReply

open Omegyu.Dsl

def fetch : Sig :=
  { name := "fetch", params := [], result := Dynamic.Input, mutability := .view }

def combine : Method .unit :=
  .view "combine" [.address, .address] Dynamic.Input fun a b => do
    let first ← Code.stmt (.call a fetch .none ())
    let second ← Code.stmt (.call b fetch .none ())
    return first.set (.there .here) (second.get (.there .here))

def contract : Contract := (Module.ofMethods [combine]).deployed "Combine"

theorem lowered : LoweredSound contract :=
  Compile.runtime_lowered _

end DynamicReply

/-! ## Nested literals and sum alternatives with dynamic payloads -/

namespace Literals

open Omegyu.Dsl

abbrev Pairs : Ty := .vector (.array Abi.tagged) 2

def nested : Method .unit :=
  .view "nested" [] Pairs (pure (.const ⟨[[(1, [65], ()), (2, [], ())], [(3, [66], ())]], rfl⟩))

def emptyWords : Method .unit :=
  .view "emptyWords" [] .u256 (pure ((Expr.const (τ := .array .unit) [(), (), ()]).count))

def contract : Contract :=
  (Module.ofMethods [nested, emptyWords, Abi.Method.primes, Abi.Method.names,
    Sum.Method.fill, Sum.Method.cancel, Sum.Method.pending]).deployed "Literals"

theorem lowered : LoweredSound contract :=
  Compile.runtime_lowered _

end Literals

/-! ## Storage list elements in both regions

Use the installed grid, list-of-mappings, sum and transient handlers of
`Storage.nested`. The unrelated note handlers store dynamic strings. -/

open Storage.Method in
def listStorage : Contract :=
  (Module.ofMethods [addRow, put, cell, rowLength, dropRow, openLedger, credit, ledger,
    pickList, chosen, scratchSum, scratchLength, scratchPushes]).deployed "ListStorage"

theorem listStorage_lowered : LoweredSound listStorage :=
  Compile.runtime_lowered _

/-! ## Multiword results from wide arithmetic, including division -/

/- Exercise the last encodable counter and its successor without
constructing the operands. Addition has no counter at any width. -/
open Compile.Wide in
example :
    maxCounter (.mul (k := 2 ^ 255 - 2)) < 2 ^ 256 ∧
    maxCounter (.wrapMul (k := 2 ^ 255 - 1)) ≥ 2 ^ 256 ∧
    maxCounter (.div (k := 2 ^ 248 - 2)) < 2 ^ 256 ∧
    maxCounter (.mod (k := 2 ^ 248 - 1)) ≥ 2 ^ 256 ∧
    maxCounter (.shl (k := 2 ^ 256 - 2)) < 2 ^ 256 ∧
    maxCounter (.shr (k := 2 ^ 256 - 1)) ≥ 2 ^ 256 ∧
    maxCounter (.add (k := 2 ^ 256)) = 0 := by decide +kernel

theorem wide_lowered_sound : LoweredSound Wide.wide768 :=
  Compile.runtime_lowered _

/-! ## Equality through nested buffers and sum alternatives -/

theorem lists_lowered : LoweredSound Abi.lists :=
  Compile.runtime_lowered _

namespace Equality

open Omegyu.Dsl

abbrev Rows : Ty := .array (.vector (.array .string) 2)

def rows : Method .unit :=
  .view "rows" [Rows, Rows] .bool fun x y => pure (Expr.eq x y)

def emptyWords : Method .unit :=
  .view "emptyWords" [.array .unit, .array .unit] .bool fun x y => pure (Expr.eq x y)

def contract : Contract :=
  (Module.ofMethods [rows, emptyWords, Sum.Method.same, Abi.Method.same]).deployed
    "Equality"

theorem lowered : LoweredSound contract :=
  Compile.runtime_lowered _

end Equality

/-! ## Byte strings in both regions, including a list under a mapping -/

namespace StoredText

open Storage.StoredText

theorem nested_lowered : LoweredSound Storage.nested :=
  Compile.runtime_lowered _

theorem lowered : LoweredSound contract :=
  Compile.runtime_lowered _

end StoredText

/-! ## Arrays of whole static values in storage -/

namespace StoredRows

theorem lowered : LoweredSound Storage.StoredRows.contract :=
  Compile.runtime_lowered _

def units : Contract :=
  (Module.ofMethods [Stored.Method.setUnits, Stored.Method.units]).deployed "Units"

theorem units_lowered : LoweredSound units :=
  Compile.runtime_lowered _

end StoredRows

/-! ## Compound values stored and loaded whole -/

theorem pages_lowered : LoweredSound Stored.Pages.contract :=
  Compile.runtime_lowered _

/-- A storage proof does not require an ABI byte-offset bound on the type.
This tests the law alone, without constructing or compiling a huge value. -/
theorem wide_storage : Compile.Sim.StorageLaw (.wide (2 ^ 64)) :=
  Compile.Sim.storage_laws _ (by decide +kernel)

/-! ## Actual sizes for deep arrays -/

/-- At this depth, multiplying the largest possible array lengths can
exceed the address space. The type alone does not settle the bound. -/
abbrev Deep : Ty := .array (.array (.array (.array .string)))

def deepEcho : Contract :=
  (Module.ofMethods [.view "deep" [Deep] Deep fun x => pure x]).deployed "DeepEcho"

example : Values.encodable [Deep] 0 = false := by decide +kernel

theorem deep_lowered : LoweredSound deepEcho := Compile.runtime_lowered _

namespace DeepPayload

open Omegyu.Dsl

example : Deep.hashFits 0 = false := by decide +kernel
example : Deep.hashFits 1 = false := by decide +kernel

structure Records where
  byKey : Val Deep → U256
  deriving Storable

def records : StoreOf Records := Store.root _

def mark : Method .unit := .procedure "mark" [Deep, .u256] fun xs v => do
  records.byKey[xs] ≔ v
  emitEvent { name := "Marked", params := [Deep, Deep, Deep], indexed := [true] }
    (xs, xs, xs, ())

def marked : Method .unit := .view "marked" [Deep] .u256 fun xs => records.byKey[xs].load

def reject : Method .unit := .procedure "reject" [Deep] fun xs =>
  revertWith { name := "Denied", params := [Deep] } (xs, ())

def contract : Contract :=
  (Module.ofMethods [mark, marked, reject]).deployed "Records"

/-- Count each copy of the shared argument in the event data. The topic,
mapping key and error also exercise three different encoding rules. -/
def scenario : Test :=
  { name := "lowering: measure deep arrays for returns, keys, events and errors"
    check := do
      let echo ← Check.deploy deepEcho 0xa11ce 0x5d
      let mut d ← Check.deploy contract 0xa11ce 0x5e
      let row : Deep.denote := [[[[Abi.utf8 "alpha", Abi.counted 65 19], []]], []]
      let cases : List (Deep.denote × U256) := [([], 7), (row, 42)]
      for (xs, v) in cases do
        let (_, result) ← Check.call echo 0xa11ce (Abi.request "deep" [Deep] (xs, ()))
        expect "echo" result (Abi.reply Deep xs)
        let (next, saved) ← Check.call d 0xa11ce (Abi.request "mark" [Deep, .u256] (xs, v, ()))
        expect "stored" saved (.returned .empty)
        let (_, denied) ← Check.call next 0xa11ce (Abi.request "reject" [Deep] (xs, ()))
        expect "error" denied (.reverted (Abi.request "Denied" [Deep] (xs, ())))
        d := next
      for (xs, v) in cases do
        let (_, read) ← Check.call d 0xa11ce (Abi.request "marked" [Deep] (xs, ()))
        expect "distinct keys" read (Abi.reply .u256 v) }

end DeepPayload

/-- The receiver reads a dynamic value even when no method touches storage. -/
def withReceiver : Contract :=
  (Module.ofMethods [Abi.Method.name]).deployed "WithReceiver"
    (receive := Receiver.ofCode (do
      let _ ← Abi.state.motto.load
      pure ()))

theorem receiver_lowered : LoweredSound withReceiver := Compile.runtime_lowered _

end Tests.Lowering
