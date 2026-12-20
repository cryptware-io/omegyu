import Omegyu
import Omegyu.Check
import Omegyu.Std.Security.Handshake

/-!
# What an author reads after a mistake

The functions that assemble a contract derive their evidence. When a
default fails, the author sees one error that says what is at fault and
what to change. It names no evidence parameter and prints no goal, because
the author wrote neither. Each case below is beside a contract that Lean
accepts.

A failed default is still a failure for a caller that asks for one, and a
contract that Lean accepts depends on no placeholder.

The mistakes about the installed value are in [Immutables](Immutables.lean).
-/

namespace Tests.Diagnostics

open Omegyu Omegyu.Dsl Omegyu.Std

structure Terms where
  keeper : Address
  cap : U256
  deriving Value

structure ICounter where
  count : View U256
  bump : Call Unit
  fund : Payable Unit
  deriving Interface

structure Counter where
  count : U256
  deriving Storage

inductive Event where
  | Bumped (count : U256)
  | Reset
  deriving Events

inductive Error where
  | Full
  | Empty
  deriving Errors

def impl : ICounter.Impl where
  count := Counter.store.count.load
  bump := do
    require (← Counter.store.count.load) < 10 else Error.revert .Full
    Counter.store.count += 1
    Event.emit (.Bumped (← Counter.store.count.load))
  fund := pure ()

def capped : ICounter.Impl.Given Terms where
  count := return (← immutable).cap
  bump := do
    let terms ← immutable
    require (← Counter.store.count.load) < terms.cap else Error.revert .Full
    Counter.store.count += 1
  fund := pure ()

def setup : Constructor [Address, U256] Terms := fun keeper cap => return .mk keeper cap

def counter : Contract := capped.module.deployed "Counter" setup

/-- info: 'Tests.Diagnostics.counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counter

/-! ## Views -/

-- A Lean parameter can choose the handler before deployment. The layout,
-- read-only check and uniformity proof must cover both choices.
def selectable (enabled : Bool) : ICounter.Impl where
  count := if enabled then Counter.store.count.load else pure 0
  bump := do
    if enabled then Counter.store.count += 1
  fund := pure ()

example (enabled : Bool) : Contract := (selectable enabled).module.deployed "Selectable"

/--
error: `count` is a view, so its code can only read, but it writes storage. Declare the method
as a `Call`, or move that to a method that is one.
-/
#guard_msgs in
example (enabled : Bool) : ICounter.Impl where
  count := do
    if enabled then Counter.store.count += 1
    Counter.store.count.load
  bump := pure ()
  fund := pure ()

/--
error: `count` is a view, so its code can only read, but it writes storage. Declare the method
as a `Call`, or move that to a method that is one.
-/
#guard_msgs in
example : ICounter.Impl where
  count := do
    Counter.store.count += 1
    Counter.store.count.load
  bump := pure ()
  fund := pure ()

/--
error: `count` is a view, so its code can only read, but it emits an event. Declare the method
as a `Call`, or move that to a method that is one.
-/
#guard_msgs in
example : ICounter.Impl where
  count := do
    Event.emit .Reset
    Counter.store.count.load
  bump := pure ()
  fund := pure ()

/--
error: `count` is a view, so its code can only read, but it sends ether. Declare the method as
a `Call`, or move that to a method that is one.
-/
#guard_msgs in
example : ICounter.Impl where
  count := do
    sendEther caller 1
    Counter.store.count.load
  bump := pure ()
  fund := pure ()

/--
error: `count` is a view, so its code can only read, but it calls `bump`, which can change
state. Declare the method as a `Call`, or move that to a method that is one.
-/
#guard_msgs in
example : ICounter.Impl where
  count := do
    (ICounter.Handle.mk self).bump
    Counter.store.count.load
  bump := pure ()
  fund := pure ()

-- A method built without an interface has no name to report.
/--
error: This method is a view, so its code can only read, but it writes storage. Declare the
method as a `Call`, or move that to a method that is one.
-/
#guard_msgs in
example : Method .unit :=
  .view "count" [] .u256 do
    Counter.store.count += 1
    Counter.store.count.load

/--
error: The code added to this view runs as part of it, so its code can only read, but it writes
storage. Declare the method as a `Call`, or move that to a method that is one.
-/
#guard_msgs in
example : Method .unit :=
  (ICounter.count.sig.implement Counter.store.count.load).guard fun _ => do
    Counter.store.count ≔ 0

example : Method .unit :=
  (ICounter.count.sig.implement Counter.store.count.load).guard fun _ => do
    require (← Counter.store.count.load) < 10 else Error.revert .Full

/--
error: A view takes no ether, because a call through its signature is static. Make a method
that changes state payable.
-/
#guard_msgs in
example : Method .unit := (ICounter.count.sig.implement Counter.store.count.load).makePayable

example : Method .unit := (ICounter.bump.sig.implement (pure ())).makePayable

/-! ## Calls -/

/--
error: This method is not payable, so a call of it carries no ether. Declare the method
`Payable` in its interface, or call it without ether.
-/
#guard_msgs in
example : Action [Address] Unit := fun target =>
  (ICounter.bump.sig.paying 1).exec target

example : Action [Address] Unit := fun target =>
  (ICounter.fund.sig.paying 1).exec target

/-! ## Interfaces -/

structure IPeer where
  quote (terms : U256) : View U256
  settle (terms : U256) : Call Bool
  accept (terms : U256) : Call U256
  wide (terms : U256) (more : U256) : Call U256
  deriving Interface

/--
error: No method of this module answers `quote`, which the interface declares. Implement the
method, or leave the interface out.
-/
#guard_msgs in
example : Module .unit := impl.module.aroundOn IPeer.interface Lock.all

example : Module .unit := impl.module.aroundOn ICounter.interface Lock.all

structure IShadow where
  count : Call U256
  deriving Interface

-- The first method under a name answers every call of it.
/--
error: A call of `count` reaches a method with another mutability than its interface declares.
The first method with that name and those parameters answers every call: give it the declared
signature, or rename it.
-/
#guard_msgs in
example : Contract :=
  (IShadow.Impl.Given.module { count := Counter.store.count.load } ++ impl.module).deployed
    "Shadowed"

/-! ## Storage -/

def first : Root (.value U256) := { name := "Shared" }
def second : Root (.value Address) := { name := "Shared" }
def other : Root (.value U256) := { name := "Other" }

structure ITouch where
  touch : Call Unit
  deriving Interface

/--
error: Two storage roots of this contract are named `Shared` and hold different data, so the
code of one would read the other's. Give each root its own name.
-/
#guard_msgs in
example : Contract :=
  ({ touch := do
      first.ref ≔ 1
      second.ref ≔ caller } : ITouch.Impl).module.deployed "Clash"

def stray : ITouch.Impl where
  touch := do
    Counter.store.count ≔ 1
    other.ref ≔ 2

/--
error: The layout does not place `Other`, which the code of this contract uses. Add the root to
the layout. A layout passed as `.extend layout` in place of `.use layout` has the remaining
roots placed for it.
-/
#guard_msgs in
example : Contract := stray.module.deployed "Stray" (layout := .use Counter.layout)

example : Contract := stray.module.deployed "Stray" (layout := .extend Counter.layout)

-- A failed deriving handler can leave declarations containing synthetic
-- proofs. Keep the messages but discard the entire invalid declaration.
open Lean Elab Command in
local elab "#isolated " cmd:command : command =>
  withoutModifyingEnv (elabCommand cmd)

/--
error: The storage roots `Tests.Diagnostics.Clash.low` and `Tests.Diagnostics.Clash.high`
overlap: `Tests.Diagnostics.Clash.low` takes slot 3 and `Tests.Diagnostics.Clash.high` takes
slot 3. Place them apart.
-/
#guard_msgs in
#isolated
structure Clash where
  low : AtSlot 3 U256
  high : AtSlot 3 U256
  deriving Storage

/--
error: The storage roots `Tests.Diagnostics.Wide.pair` and `Tests.Diagnostics.Wide.next`
overlap: `Tests.Diagnostics.Wide.pair` takes slots 3 to 4 and `Tests.Diagnostics.Wide.next`
takes slot 4. Place them apart.
-/
#guard_msgs in
#isolated
structure Wide where
  pair : AtSlot 3 (U256 × U256)
  next : AtSlot 4 U256
  deriving Storage

structure Low where
  low : AtSlot 0 U256
  deriving Storage

structure High where
  high : AtSlot 0 U256
  deriving Storage

/--
error: The storage roots `Tests.Diagnostics.Low.low` and `Tests.Diagnostics.High.high` overlap:
`Tests.Diagnostics.Low.low` takes slot 0 and `Tests.Diagnostics.High.high` takes slot 0. Place
them apart.
-/
#guard_msgs in
example : Layout := Low.layout.append High.layout

example : Layout := Low.layout.append Counter.layout

/-! ## Storage that a part reserves -/

/--
error: This code writes the storage root `Omegyu.Std.Initializable.version`, which another part
of the contract reserves. Only the operations of that part may read or write it. Use those
operations, or keep this data under another root.
-/
#guard_msgs in
example : Contract :=
  UUPS.owned "Meddling"
    ({ touch := do Initializable.version.ref ≔ 7 } : ITouch.Impl.Given UUPS.Self).module

/--
error: This code delegates to the code of another contract, which could change the storage root
`Omegyu.Std.ERC1967Proxy.Slots.implementation`. Another part of the contract reserves that
root, and only the operations of that part may change it.
-/
#guard_msgs in
example : Contract :=
  UUPS.owned "Delegating"
    ({ touch := do let _ ← delegateCall caller (raw []) } : ITouch.Impl.Given UUPS.Self).module

example : Contract :=
  UUPS.owned "Owned"
    ({ touch := do Counter.store.count ≔ 7 } : ITouch.Impl.Given UUPS.Self).module Counter.layout

/-! ## Declared events and errors -/

inductive Fewer where
  | Reset
  deriving Events

inductive Less where
  | Empty
  deriving Errors

/--
error: The code of this contract emits `Bumped`, which is not among the events it declares. Add
the event to the declared ones, or leave `declared` out to declare what the code emits.
-/
#guard_msgs in
example : Contract := impl.module.deployed "Pinned" (declared := .of Fewer Error)

/--
error: The code of this contract can revert with `Full`, which is not among the errors it
declares. Add the error to the declared ones, or leave `declared` out to declare what the code
raises.
-/
#guard_msgs in
example : Contract := impl.module.deployed "Pinned" (declared := .of Event Less)

example : Contract := impl.module.deployed "Pinned" (declared := .of Event Error)

/-! ## Parts -/

/--
error: Lean couldn't establish that the parts initialize separate storage cells.
Give each part its own root, or pass `distinct :=` to prove that their paths under a shared
root are distinct.
-/
#guard_msgs (whitespace := lax) in
example : Contract := (ERC20.issued {} ++ ERC20.issued {}).deployed "Twice"

-- Sharing a root alone doesn't imply that two paths overlap.
private def pair : Root (.prod (.value .u256) (.value .u256)) :=
  { name := "Tests.Diagnostics.pair" }

private def siblings : Part [] Unit :=
  (∅ : Module .unit).behind.once pair.ref.fst ++ (∅ : Module .unit).behind.once pair.ref.snd

example : Contract := siblings.deployed "Siblings" (distinct := by
  refine .cons ?_ (.cons (fun _ h => nomatch h) .nil)
  intro b mem
  change b ∈ [⟨pair.ref.snd⟩] at mem
  obtain rfl := List.mem_singleton.mp mem
  refine .inr (.inr ?_)
  intro c path left right
  have eq := left.trans right.symm
  change (Except.ok [Step.fst] : Except Failure (List Step)) = .ok [.snd] at eq
  contradiction)

/--
error: This part keeps its value in storage, as code behind a proxy does, so it has no
constructor to deploy with. Deploy it with `proxied`, or leave `kept` out to install the value
in the code.
-/
#guard_msgs in
example : Contract := ((capped.module.behind setup).kept "terms").deployed "Kept"

/--
error: This part's constructor returns a value for its code to hold, but every proxy runs the
same code. Keep the value in storage first: `part.kept "<name>"`.
-/
#guard_msgs in
example : Contract := (capped.module.behind setup).proxied "Proxied"

/--
error: A storage root of this part already has the name of the kept value, which would
overwrite it. Keep the value under a name of its own.
-/
#guard_msgs in
example : Part [Address, U256] Unit :=
  (capped.module.behind setup).kept "Tests.Diagnostics.Counter.count"

/--
error: The kept value has the name of the storage root where initialization records that it
ran. Keep the value under another name.
-/
#guard_msgs in
example : Part [Address, U256] Unit :=
  (capped.module.behind setup).kept Initializable.version.name

example : Contract := ((capped.module.behind setup).kept "terms").proxied "Proxied"

/-! ## Managed writes -/

structure IAdmin where
  reset : Call Unit
  deriving Interface

def admin : IAdmin.Impl where
  reset := do Counter.store.count ≔ 0

/--
error: `reset` changes state, but it is in neither `restricted` nor `publicWrites`. List every
method that changes state in one of them, so that none stays open by accident.
-/
#guard_msgs in
example : Part [Address] Unit :=
  AccessManaged.managed (impl.module ++ admin.module).behind
    { restricted := [ICounter.bump.sig, ICounter.fund.sig] }

/-- error: `count` is a view, and views stay public. List only methods that change state. -/
#guard_msgs in
example : Part [Address] Unit :=
  AccessManaged.managed impl.module.behind
    { restricted := [ICounter.bump.sig, ICounter.fund.sig, ICounter.count.sig] }

/-- error: `reset` is listed, but this module has no method with that signature. -/
#guard_msgs in
example : Part [Address] Unit :=
  AccessManaged.managed impl.module.behind
    { restricted := [ICounter.bump.sig, ICounter.fund.sig, IAdmin.reset.sig] }

/-- error: `bump` is in both `restricted` and `publicWrites`. List it in one. -/
#guard_msgs in
example : Part [Address] Unit :=
  AccessManaged.managed impl.module.behind
    { restricted := [ICounter.bump.sig, ICounter.fund.sig], publicWrites := [ICounter.bump.sig] }

example : Part [Address] Unit :=
  AccessManaged.managed impl.module.behind
    { restricted := [ICounter.bump.sig], publicWrites := [ICounter.fund.sig] }

/-! ## A contract composed of parts

Lean elaborates `(a ++ b).deployed …` once it knows what `a ++ b` is. Its
defaults still fail with one message. -/

/--
error: The code of this contract can revert with `Full`, which is not among the errors it
declares. Add the error to the declared ones, or leave `declared` out to declare what the code
raises.
-/
#guard_msgs in
example : Contract :=
  (capped.module ++ admin.module).deployed "Composed" setup (declared := .of Event Less)

/--
error: The code of this contract can revert with `Full`, which is not among the errors it
declares. Add the error to the declared ones, or leave `declared` out to declare what the code
raises.
-/
#guard_msgs in
example : Contract :=
  (capped.module ++ admin.module) |>.deployed "Composed" setup (declared := .of Event Less)

example : Contract := (capped.module ++ admin.module).deployed "Composed" setup

/-! ## Handshakes -/

def channel : Std.Handshake where
  id := "tests.diagnostics.channel"
  settle := fun terms => pure terms

/--
error: The peer's method is a view, and a view cannot call back. Name a method that can change
state.
-/
#guard_msgs in
example : Action [Address, U256] U256 := fun peer terms =>
  channel.run peer terms IPeer.quote.sig (terms, ())

/--
error: The peer answers a request with the receipt of the callback, a `U256`. Name a method of
the peer that returns one.
-/
#guard_msgs in
example : Action [Address, U256] U256 := fun peer terms =>
  channel.run peer terms IPeer.settle.sig (terms, ())

example : Action [Address, U256] U256 := fun peer terms =>
  channel.run peer terms IPeer.accept.sig (terms, ())

/--
error: A callback takes the terms and returns the receipt, without ether. Declare it as
`accept (terms : U256) : Call U256`.
-/
#guard_msgs in
example : Std.Handshake.Port := channel.port IPeer.wide.sig

/--
error: Two ports are of one channel. Give each port a channel with an identifier of its own.
-/
#guard_msgs in
example : Module .unit :=
  Std.Handshake.installAll [channel.port IPeer.accept.sig, channel.port IPeer.accept.sig]
    impl.module

example : Module .unit := channel.install IPeer.accept.sig impl.module

/-! ## Upgrades -/

/--
error: A migration starts from an initialized version and moves to a later one. Give versions
with `0 < prior` and `prior < next`.
-/
#guard_msgs in
example : Initializable.Migration := { prior := 2, next := 2 }

example : Initializable.Migration := { prior := 1, next := 2 }

/-! ## One mistake, one message

A default whose goal mentions an error that Lean has reported stays quiet,
and so does a default that waits for the one that failed. -/

/-- error: Unknown identifier `missing` -/
#guard_msgs in
example : Contract := capped.module.deployed "Counter" missing

-- Methods bound by `let` keep their values in the evidence.
example : Contract :=
  let one : Method .unit := .view "one" [] .u256 (pure 1)
  (Module.ofMethods [one]).deployed "ViaLet"

/-! ## A failure is still a failure

A caller that asks whether a term fails gets the failure, not a report. A
tactic around a default takes the report back with its other effects. -/

example : True := by
  fail_if_success have : Contract := capped.module.deployed "Counter"
  fail_if_success have : Contract := impl.module.deployed "Pinned" (declared := .of Fewer Error)
  fail_if_success
    have : Contract :=
      (capped.module ++ admin.module).deployed "Composed" setup (declared := .of Event Less)
  have : Contract := impl.module.deployed "Pinned" (declared := .of Event Error)
  trivial

example : Contract := by
  first
    | exact (capped.module ++ admin.module).deployed "Composed" setup
        (declared := .of Event Less)
    | exact (capped.module ++ admin.module).deployed "Composed" setup

-- A tactic block reports as a term does.
/--
error: The code of this contract can revert with `Full`, which is not among the errors it
declares. Add the error to the declared ones, or leave `declared` out to declare what the code
raises.
-/
#guard_msgs in
example : Contract := by
  exact (capped.module ++ admin.module).deployed "Composed" setup (declared := .of Event Less)

/-! ## Messages of the guard itself -/

/-- error: Keep the value under another name. -/
#guard_msgs in
example : False := by refuse "Keep the value under another name."

def Small (limit : Nat) (xs : List Nat) : Prop := ∀ x ∈ xs, x < limit

instance (limit : Nat) (xs : List Nat) : Decidable (Small limit xs) :=
  inferInstanceAs (Decidable (∀ x ∈ xs, x < limit))

@[explains Small] def Small.problem (limit : Nat) (xs : List Nat) : String :=
  match xs.find? (limit ≤ ·) with
  | some x => s!"{x} is not below {limit}."
  | none => ""

/-- Holds of any evidence, and mentions it. -/
def Seen {p : Prop} (_ : p) : Prop := True

instance {p : Prop} (h : p) : Decidable (Seen h) := isTrue trivial

/-- Takes its evidence by default, twice. The goal of the second default
mentions the first, so it stays quiet when the first has failed. -/
def bounded (limit : Nat) (xs : List Nat) (small : Small limit xs := by derived decide)
    (_seen : Seen small := by derived decide) : Nat := limit

/-- error: 30 is not below 10. -/
#guard_msgs in
example : Nat := bounded 10 [1, 30]

example : Nat := bounded 10 [1, 3]

/-- The first default's goal waits for the limit, which the second default
determines. The second one runs first. -/
def limited {limit : Nat} (xs : List Nat) (_small : Small limit xs := by derived decide)
    (_ten : limit = 10 := by derived rfl) : Nat := limit

/-- error: 30 is not below 10. -/
#guard_msgs in
example : Nat := limited [1, 30]

example : limited [1, 3] = 10 := rfl

-- An alternative that fails gives way to the next one, and the last one reports.
def either (limit : Nat) (xs : List Nat)
    (_small : Small limit xs := by
      first | derived (exact absurd rfl (by decide)) | derived decide) :
    Nat := limit

/-- error: 30 is not below 10. -/
#guard_msgs in
example : Nat := either 10 [1, 30]

example : Nat := either 10 [1, 3]

/-- A configuration that derives its evidence, as a library's does. -/
structure Limits where
  cap : Nat := 30
  small : Small 10 [cap] := by derived decide

def capOf (limits : Limits) : Nat := limits.cap

-- Lean elaborates `{}` once it knows which structure the braces stand for.
/-- error: 30 is not below 10. -/
#guard_msgs in
example : Nat := capOf {}

example : Nat := capOf { cap := 3 }

example : True := by
  fail_if_success have : Nat := capOf {}
  fail_if_success have : Nat := limited [1, 30]
  have : Nat := capOf { cap := 3 }
  trivial

/--
error: An explanation of `Tests.Diagnostics.Small` returns a `String` and takes the arguments of
`Tests.Diagnostics.Small` in order, or the list in which the relation fails pairwise.
-/
#guard_msgs in
@[explains Small] def Small.wrong (limit : Nat) : String := s!"{limit}"

end Tests.Diagnostics
