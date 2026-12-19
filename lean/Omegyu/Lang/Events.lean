import Omegyu.Lang.Derived
import Omegyu.Lang.Value
import Omegyu.Lang.Abi
import Omegyu.Lang.State

/-!
# Events and errors as Lean types

A contract's events are a Lean inductive, one constructor for each event,
and so are its errors.  `Events E` lists the cases of `E`: the declaration
of each event, which code emits, and the Lean event its arguments' values
are, which a law reads back from a log (`Events.read`).  `Errors E` is the
same for errors and failures.  `Omegyu/Dsl/Deriving.lean` derives both
from the inductive; a constructor that holds the events of a part adds
that part's cases, so a contract's events are the sum of its parts'.

`Declared` is what a contract declares it emits and reverts with: by
default what its code does, or a list pinned by the author, which
`Contract` checks its code against.
-/

namespace Omegyu

/-- One event of an event type: its declaration, and the Lean event the
values of its arguments are. -/
structure EventCase (E : Type) where
  decl : EventDecl
  build : Values decl.params → E

/-- One error of an error type, as `EventCase` is of an event type. -/
structure ErrorCase (E : Type) where
  decl : ErrorDecl
  build : Values decl.params → E

/-- The case as a case of a larger type, through one of its constructors. -/
def EventCase.map {E F : Type} (f : E → F) (c : EventCase E) : EventCase F :=
  ⟨c.decl, fun vs => f (c.build vs)⟩

/-- The case as a case of a larger type, through one of its constructors. -/
def ErrorCase.map {E F : Type} (f : E → F) (c : ErrorCase E) : ErrorCase F :=
  ⟨c.decl, fun vs => f (c.build vs)⟩

/-- The events of an event type. -/
class Events (E : Type) where
  cases : List (EventCase E)

/-- The errors of an error type. -/
class Errors (E : Type) where
  cases : List (ErrorCase E)

namespace Events

/-- The declarations of the events. -/
def decls (E : Type) [Events E] : List EventDecl := (cases (E := E)).map (·.decl)

/-- The first case matching the declaration, applied to the values
the handler emitted. -/
def read (E : Type) [Events E] (e : Emitted) : Option E :=
  (cases (E := E)).findSome? fun c =>
    if h : e.event = c.decl then some (c.build (h ▸ e.values)) else none

/-- No events. -/
instance empty : Events Empty := ⟨[]⟩

end Events

namespace Errors

/-- The declarations of the errors. -/
def decls (E : Type) [Errors E] : List ErrorDecl := (cases (E := E)).map (·.decl)

/-- The error a failure is, when it is one of these. -/
def read (E : Type) [Errors E] : Failure → Option E
  | .error d ws =>
    (cases (E := E)).findSome? fun c =>
      if d = c.decl then (Values.decode c.decl.params ws).map c.build else none
  | _ => none

/-- No errors. -/
instance empty : Errors Empty := ⟨[]⟩

end Errors

/-- The events and errors a contract declares: by default those its code
emits and raises, read off it (`inferred`); or a list its code must keep
to, pinned by the author (`pinned`), such as the cases of a Lean type. -/
inductive Declared where
  | inferred
  | pinned (events : List EventDecl) (errors : List ErrorDecl)
  deriving Inhabited

namespace Declared

/-- The events of `E` and the errors of `R`, pinned. -/
def of (E R : Type) [Events E] [Errors R] : Declared := .pinned (Events.decls E) (Errors.decls R)

/-- These with more errors, each once. -/
def raising (errors : List ErrorDecl) : Declared → Declared
  | .inferred => .inferred
  | .pinned es rs => .pinned es (rs ++ errors.filter (· ∉ rs))

/-- What the code emits is declared: anything when inferred, the pinned
events otherwise. -/
def Emits : Declared → List EventDecl → Prop
  | .inferred, _ => True
  | .pinned events _, emitted => ∀ e ∈ emitted, e ∈ events

/-- What the code raises is declared: anything when inferred, the pinned
errors otherwise. -/
def Raises : Declared → List ErrorDecl → Prop
  | .inferred, _ => True
  | .pinned _ errors, raised => ∀ e ∈ raised, e ∈ errors

instance : (d : Declared) → (es : List EventDecl) → Decidable (d.Emits es)
  | .inferred, _ => isTrue trivial
  | .pinned events _, emitted => inferInstanceAs (Decidable (∀ e ∈ emitted, e ∈ events))

instance : (d : Declared) → (es : List ErrorDecl) → Decidable (d.Raises es)
  | .inferred, _ => isTrue trivial
  | .pinned _ errors, raised => inferInstanceAs (Decidable (∀ e ∈ raised, e ∈ errors))

/-- What a default proof reports about an event the code emits and the
contract does not declare. -/
@[explains Declared.Emits] def Emits.problem : Declared → List EventDecl → String
  | .inferred, _ => ""
  | .pinned events _, emitted =>
    match emitted.find? (· ∉ events) with
    | some e =>
      s!"The code of this contract emits `{e.name}`, which is not among the events it \
        declares. Add the event to the declared ones, or leave `declared` out to declare \
        what the code emits."
    | none => ""

/-- What a default proof reports about an error the code raises and the
contract does not declare. -/
@[explains Declared.Raises] def Raises.problem : Declared → List ErrorDecl → String
  | .inferred, _ => ""
  | .pinned _ errors, raised =>
    match raised.find? (· ∉ errors) with
    | some e =>
      s!"The code of this contract can revert with `{e.name}`, which is not among the errors \
        it declares. Add the error to the declared ones, or leave `declared` out to declare \
        what the code raises."
    | none => ""

end Declared

/-- Proves that what code emits or raises is declared: at once when the
contract infers it, by evaluating the code against the pinned list
otherwise. -/
macro "declared_proof" : tactic =>
  `(tactic| derived first | exact True.intro | decide +kernel)
end Omegyu
