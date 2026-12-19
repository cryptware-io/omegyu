import Examples.Storage.ExplicitLayout
import Omegyu.Check
import Omegyu.Compile.Law.Sound.Lowered
import Tests.Unit

/-!
# Relative storage offsets in both regions

The same record is placed twice. Its child starts forty slots from the
record base. The first child field in source order has to skip the second
field's explicit slot zero.
-/

namespace Tests.RelativeLayout

open Omegyu Omegyu.Dsl Omegyu.Check
open Examples.ExplicitLayout (Totals)

structure Child where
  next : U256
  first : AtSlot 0 Totals
  last : AtSlot 3 U256
  deriving Storable

structure Namespaced where
  child : AtNamespace "example.totals" Child
  other : U256
  deriving Storable

example : Namespaced.offsets.placed.map (·.base) =
    [0, 0xfc2015387d0e3b75f5b5705781c582951404c49eb63788868cad6640be10a200] := rfl

/-- The first automatic member needs four contiguous slots. The last
member cannot move back into the gap in front of the pinned marker. -/
structure Ordered where
  child : Child
  marker : AtSlot 1 U256
  tail : U256
  deriving Storable

example : Ordered.offsets.placed.map (·.base) = [1, 2, 6] := rfl
example : (Shape.of Ordered).span = 7 := rfl
example : (Ordered.offsets.placed.get ⟨0, by decide⟩).base = 1 := Ordered.Positions.marker

structure Parent where
  marker : U256
  child : AtSlot 40 Child
  books : Address → Child
  deriving Storable

structure State where
  automatic : U256
  scratch : Transient U256
  saved : AtSlot 0 Parent
  temporary : AtSlot 0 Parent .transient
  deriving Storage

example : Child.offsets.placed.map (·.base) = [0, 1, 3] := rfl
example : Parent.offsets.placed.map (·.base) = [0, 1, 40] := rfl
example : (Shape.of Parent).span = 44 := rfl
example : State.layout.base? State.Roots.automatic.decl =
    some (Layout.namespaceSlot State.Roots.automatic.name) := by decide +kernel
example : State.layout.base? State.Roots.scratch.decl =
    some (Layout.namespaceSlot State.Roots.scratch.name) := by decide +kernel

/-- The child is valid alone, but the whole parent must fit at its base. -/
example : True := by
  fail_if_success
    have : Layout := { placed := [State.Roots.temporary.atSlot (2 ^ 256 - 43)] }
  fail_if_success
    have : Layout := { placed := [State.Roots.saved.atSlot 0, State.Roots.automatic.atSlot 43] }
  trivial

def setLast : Action.On Child [U256] Unit := fun child value => do
  child.last ≔ value

def save : Action.On Parent [U256] Unit := fun record value => do
  record.marker ≔ value
  record.child.first.count += 1
  record.child.next ≔ value
  setLast record.child (value + 1)
  setLast record.books[caller] (value + 2)

def write : Action [] Unit := do
  save State.store.saved 10
  save State.store.temporary 20
  State.store.automatic ≔ 30
  State.store.scratch ≔ 40

def contract : Contract :=
  (Module.ofMethods [.procedure "write" [] write]).deployed "Nested"
    (layout := .extend State.layout)

/-- A namespace and numeric slots are available in either region. -/
structure Swapped where
  fixed : AtSlot 7 Parent
  named : AtNamespace "example.totals" Parent .transient
  deriving Storage

example : Swapped.layout.base? Swapped.Roots.fixed.decl = some 7 := by decide +kernel

/-- The active reference determines the placement, including roots
touched only during construction. The two regions can share a slot. -/
structure Direct where
  duringSetup : AtSlot 9 U256
  scratch : AtSlot 9 U256 .transient
  deriving Storage

def init : Action [] Unit := do Direct.store.duringSetup ≔ 1

def entries : Module .unit :=
  .ofMethods [.procedure "touch" [] (do Direct.store.scratch ≔ 1)]

def direct := entries.deployed "Direct" init

theorem placed :
    direct.layout.base? Direct.Roots.duringSetup.decl = some 9 ∧
    direct.layout.base? Direct.Roots.scratch.decl = some 9 := by decide +kernel

/-- The wrong slot is rejected even when the proposed layout itself
is valid and covers every declaration. -/
example : True := by
  let shifted := Direct.layout.shift 1 0
  have : Layout.For direct.roots := .use shifted
  fail_if_success
    have : Contract := entries.deployed "Wrong" init (layout := .use shifted)
  fail_if_success
    have : Contract := entries.deployed "WrongExtension" init (layout := .extend shifted)
  have : Contract := entries.deployed "Extended" init (layout := .extend Direct.layout)
  have : Contract := entries.deployed "Right" init (layout := .use Direct.layout)
  trivial

open Compile.Sim

theorem lowered : LoweredSound contract :=
  Compile.runtime_lowered _

def scenario : Test :=
  { name := "layout: relative packed fields, automatic fields and mapping values in both regions"
    check := do
      let d ← deploy contract 1 100
      let (d, r) ← call d 1 (calldata "write" [] [])
      expect "write" r (.returned .empty)
      let entry := U256.ofBytes (Keccak.hash (wordBytes [1, 1]))
      for (slot, saved, temporary) in [
          (0, 10, 20), (40, 1, 1), (41, 10, 20), (42, 0, 0), (43, 11, 21), (BitVec.ofNat 256 (Layout.namespaceSlot State.Roots.automatic.name), 30, 0),
          (BitVec.ofNat 256 (Layout.namespaceSlot State.Roots.scratch.name), 0, 40),
          (entry + 3, 12, 22)] do
        expect s!"persistent {slot}" (d.world.sload d.address slot) saved
        expect s!"transient {slot}" (d.world.transient.getD (d.address, slot) 0) temporary }

end Tests.RelativeLayout
