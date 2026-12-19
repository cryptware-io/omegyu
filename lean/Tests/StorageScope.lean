import Omegyu.Compile.Law.Sound.Reservation
import Omegyu.Check
import Omegyu.Std.Data.List
import Tests.Unit

/-! # Storage footprints for both EVM regions and nested values -/

namespace Tests.StorageScope

open Omegyu Omegyu.Dsl Omegyu.Compile Omegyu.Compile.Sim

private def samples (r : Region) : Root (.list (.value .u256)) := ⟨"samples", r, .raw⟩
private def scalar (r : Region) : Root (.value .u256) := ⟨"scalar", r, .raw⟩

private def record (r s : Region) : Method .unit := Method.returning "record" [] .u256 do
  (samples r).ref.push 7
  (scalar s).ref.load

private def base := (keccakWords [0]).toNat
private def shared : Layout := { placed :=
  [⟨(samples .persistent).decl, 0⟩, ⟨(scalar .persistent).decl, base⟩] }

private def persistent : Contract :=
  (Module.ofMethods [record .persistent .persistent]).deployed "Persistent" (layout := .use shared)

private def temporary : Contract :=
  (Module.ofMethods [record .transient .transient]).deployed "Temporary" (layout := .use
    { placed := [⟨(samples .transient).decl, 0⟩, ⟨(scalar .transient).decl, base⟩] })

private def separate : Contract :=
  (Module.ofMethods [record .persistent .transient]).deployed "Separate" (layout := .use
    { placed := [⟨(samples .persistent).decl, 0⟩, ⟨(scalar .transient).decl, base⟩] })

private def ctx := Check.context {} 21 20 0

private def safe (c : Contract) (data : ByteArray) (s : State := {}) : Bool :=
  (Compile.StorageScope.check c.layout (Requirements.call c ctx data s).slots).isOk

/-- A static reservation at the first element rules out every purported
domain containing that access, independently of the rest of the domain. -/
theorem rejected {xs : List Slot.Access} (hit : ⟨.persistent, [0], 0⟩ ∈ xs) :
    ¬Nonempty (Compile.StorageScope shared xs) := by
  rintro ⟨scope⟩
  apply scope.separates.clear (scope.includes _ hit)
  refine ⟨⟨(scalar .persistent).decl, base⟩, List.mem_cons_of_mem _ List.mem_cons_self, rfl, ?_, ?_⟩
  · simp [base]
  · simp [Placed.stop, base, scalar, Root.decl, Shape.span, Ty.size]

private def places : Test :=
  { name := "storage: push and read a statically placed scalar in the same or a different region"
    check := do
      let data := Check.calldata "record" [] []
      for c in [persistent, temporary] do
        expect c.name (safe c data) false
        expect "compile refuses the layout" (Compile.compile c).isOk false
        expect "direct linking refuses it too" (Compile.link c ⟨#[0]⟩).isOk false
      expect "different regions" (safe separate data) true
      let deployed ← Check.deploy separate 20 21
      let (_, out) ← Check.call deployed 20 data
      expect "independent read" out (.returned (wordBytes [0]))
      expect "unknown selector" (safe persistent (Check.calldata "other" [] [])) true }

private def raw : Contract := (Module.ofMethods [
  Method.returning "record" [.u256] .u256 fun i => do
    ((samples .persistent).ref.item i).set 7
    (samples .persistent).ref.length,
  Method.procedure "append" [] do (samples .persistent).ref.push 17,
  Method.returning "stale" [] .u256 do
    let l := (samples .persistent).ref
    let x ← l.at 0
    l.shrink
    x.load
  ]).deployed "Indexed"

private def offsets : Test :=
  { name := "storage: raw indices that wrap into the count and colliding offsets"
    check := do
      let write (i : U256) := safe raw (Check.calldata "record" [.u256] [i])
      expect "ordinary index" (write 0) true
      let some head := raw.layout.base? (samples .persistent).decl | throw "missing list"
      let first := keccakWords [BitVec.ofNat 256 head]
      let alias := BitVec.ofNat 256 head - first
      let record (i : U256) := Check.calldata "record" [.u256] [i]
      let denied := Check.Ended.reverted (Failure.panic 0x32).data
      let empty ← Check.deploy raw 20 21
      for i in [0, alias, -1] do
        let (_, result) ← Check.call empty 20 (record i)
        expect "empty list" result denied
      expect "panic before the invalid access" (write alias) true
      let (one, _) ← Check.call empty 20 (Check.calldata "append" [] [])
      let (_, result) ← Check.call one 20 (record 0)
      expect "in bounds" result (.returned (wordBytes [1]))
      let (_, expired) ← Check.call one 20 (Check.calldata "stale" [] [])
      expect "revalidate the handle" expired denied
      let forged := ({} : State).write .persistent "samples" [] .u256 (-1)
      expect "reject aliases even with a forged initial count" (safe raw (record alias) forged) false
      let a : Slot.Access := ⟨.persistent, [4], 1⟩
      let b : Slot.Access := ⟨.persistent, [5], (a.slot keccakWords - keccakWords [5]).toNat⟩
      let accepts (xs : List Slot.Access) := (Compile.StorageScope.check .empty xs).isOk
      expect "same location twice" (accepts [a, a]) true
      expect "first only" (accepts [a]) true
      expect "second only" (accepts [b]) true
      expect "shifted alias" (accepts [a, b]) false
      expect "other region" (accepts [a, { b with region := .transient }]) true
      expect "modular duplicate" (accepts [a, { a with offset := 1 + 2^256 }]) false }

private def nested : Test :=
  { name := "storage: nested array of long byte strings and a shortened live prefix"
    check := do
      let τ : Ty := .array (.array .bytes)
      let a := keccakWords [3]
      let b := keccakWords [a]
      let payload := keccakWords [b]
      let dynamic : FieldDecl := ⟨"v", .transient, .value (.array (.array .bytes))⟩
      let fixed := (scalar .transient).decl
      let some l := Layout.checked [⟨dynamic, 3⟩, ⟨fixed, (payload + 1).toNat⟩]
        | throw "bad static control"
      let slots (n : Nat) := locations l .transient "v" [] τ [[List.replicate n 7]]
      let check (n : Nat) := (Compile.StorageScope.check l (slots n)).isOk
      expect "short inline" (check 31) true
      expect "one word" (check 32) true
      expect "live second word" (check 33) false }

private def populate : Action [U256] Unit := fun n => do
  let _ ← forRange n (0 : Expr _ .u256) fun i acc => do
    (samples .persistent).ref.push i
    return acc + 1
  pure ()

private def branch : Contract := (Module.ofMethods [
    Method.procedure "write" [.bool, .u256] fun stop n => do
      if stop then panicWith 17
      populate n
      panicWith 18
  ]).deployed "Branch" populate (layout := .use
    { placed := [⟨(samples .persistent).decl, 0⟩, ⟨(scalar .persistent).decl, base + 1⟩] })

private def execution : Test :=
  { name := "storage: constructor, branch, early failure and successive loop writes"
    check := do
      let init (n : U256) :=
        let q := Requirements.creation branch ctx (wordBytes [n]) {}
        (Compile.StorageScope.check branch.layout q.slots).isOk
      let invoke (early n : U256) := safe branch (Check.calldata "write" [.bool, .u256] [early, n])
      let reserve (q : Requirements) := (Reservation.check branch.layout q).isOk
      let constructor := Requirements.creation branch ctx (wordBytes [1]) {}
      let run (early : U256) :=
        Requirements.call branch ctx (Check.calldata "write" [.bool, .u256] [early, 2]) {}
      expect "no writes past the early panic" (reserve (constructor.merge (run 1))) true
      expect "include writes before rollback" (reserve (constructor.merge (run 0))) false
      expect "one constructor write" (init 1) true
      expect "second constructor write" (init 2) false
      expect "invalid bool" (invoke 2 2) true
      expect "early panic" (invoke 1 2) true
      expect "one iteration" (invoke 0 1) true
      expect "alias before rollback" (invoke 0 2) false }

private def ranges : Test :=
  { name := "storage: modular range index, nested headers and fixed offsets"
    check := do
      let last : U256 := -1
      let w (r : Region) (start : U256) (n : Nat) : Slot.Window := ⟨r, [start], n⟩
      let check (xs : List Slot.Window) := Slot.Window.check (fun ws => ws.headD 0) .empty xs
      expect "last word" (check [w .persistent last 1, w .persistent 0 1]) true
      expect "wrap" (check [w .persistent last 2, w .persistent 0 1]) false
      expect "separate regions" (check [w .persistent last 2, w .transient 0 1]) true
      expect "whole ring" (check [w .persistent 9 (2 ^ 256)]) true
      expect "more than a ring" (check [w .persistent 0 (2 ^ 256 + 1)]) false
      expect "empty" (check [w .persistent 0 0, w .persistent 0 1]) true
      let shape : Shape := .prod (.gap 4) (.sum [.gap 1, .value (.vector (.tuple [.bool,
        .array (.tuple [.u256, .bytes])]) 2)])
      let d : FieldDecl := ⟨"rows", .persistent, shape⟩
      let slot (i : Nat) := keccakWords [BitVec.ofNat 256 (7 + 2 * i)]
      let valid (b : U256) : Except String Bool := do
        let some l := Layout.checked [⟨d, 0⟩, ⟨(scalar .persistent).decl, b.toNat⟩]
          | throw "overlapping static fields"
        return l.checkedHeaders
      expect "first member" (← valid (slot 0)) false
      expect "stride" (← valid (slot 1 + 1)) false
      expect "nested header" (← valid (keccakWords [slot 1 + 1])) false
      expect "past first element" (← valid (slot 1 + 2)) true }

private def resizer (r s : Region) : Contract := (Module.ofMethods [
    Method.procedure "resize" [.u256] fun n => (samples r).ref.count.set n,
    Method.returning "read" [] .u256 do ((samples r).ref.item 0).load
  ]).deployed "Resize" (layout := .use
    { placed := [⟨(samples r).decl, 0⟩, ⟨(scalar s).decl, base + 1⟩]
      fits := by cases r <;> cases s <;> decide +kernel
      apart := by cases r <;> cases s <;> decide +kernel
      named := by cases r <;> cases s <;> decide }
    (by cases r <;> cases s <;> decide +kernel))

private def counts : Test :=
  { name := "storage: reserve the range made live by a count without accessing any element"
    check := do
      for r in [Region.persistent, .transient] do
        for s in [Region.persistent, .transient] do
          let c := resizer r s
          let resize (n : U256) := Requirements.call c ctx (Check.calldata "resize" [.u256] [n]) {}
          let accepts (q : Requirements) := (Reservation.check c.layout q).isOk
          let before := ({} : State).write r "samples" [] .u256 2
          let read := Requirements.call c ctx (Check.calldata "read" [] []) before
          expect "count only" (resize 2).slots.length 0
          expect "empty" (accepts (resize 0)) true
          expect "one word" (accepts (resize 1)) true
          expect "second word" (accepts (resize 2)) (r != s)
          expect "wraps into own header" (accepts (resize (-1))) false
          expect "implicit count load" (accepts read) (r != s)
          expect "same header twice" (accepts ((resize 1).merge (resize 1))) true
          expect "grew" (accepts ((resize 1).merge (resize 2))) (r != s)
          expect "shrank" (accepts ((resize 2).merge (resize 1))) (r != s) }

private def rows : Root (.map .u256 (.prod (.value .bool)
    (.list (.prod (.value .u256) (.value .u256))))) := ⟨"rows", .persistent, .raw⟩

private def rowsLayout : Layout := { placed :=
  [⟨rows.decl, 3⟩, ⟨(scalar .persistent).decl, (keccakWords [keccakWords [7, 3] + 1] + 3).toNat⟩] }

private def strides : Test :=
  { name := "storage: reserve both words of each row below a mapping and product"
    check := do
      let c := (Module.ofMethods [
        Method.procedure "resize" [.u256] fun n => (rows.ref.get 7).snd.count.set n
      ]).deployed "Rows" (layout := .use rowsLayout)
      let check (n : U256) :=
        let q := Requirements.call c ctx (Check.calldata "resize" [.u256] [n]) {}
        (Reservation.check c.layout q).isOk
      expect "one row" (check 1) true
      expect "last word of second row" (check 2) false
      expect "range larger than the slot space" (check (-1)) false }

def tests : List Test := [places, offsets, nested, execution, ranges, counts, strides]

end Tests.StorageScope
