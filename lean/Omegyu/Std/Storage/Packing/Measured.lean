import Omegyu.Std.Storage.Packing.Nested
import Omegyu.Std.Storage.Packing.Request.Law

/-!
# Combining value and child formats

A node can mix ordinary payloads with narrower, checked references.
The same constructors that assemble its codec accumulate the source
widths and a proof of the space needed at each alignment.
-/

namespace Omegyu.Std.Packing

structure Measured (t : Ty) extends Format t where
  request : Request
  tight : request.Tight stop
  change : Change side

structure Members (ts : List Ty) where
  fields : Fields ts
  requests : List Request
  tight : fields.Tight requests
  change : Change (.tuple fields.sides)

variable {t : Ty} {ts : List Ty}

def Measured.value (t : Ty) : Measured t where
  toFormat := layout t
  request := Request.ofType t
  tight := layout_tight t
  change := Change.ofType t

def Measured.representation (f : Measured t) : Schema t :=
  Change.finish f.toFormat f.change

/-- Dynamic conversion preserves the exact slot bound for the node's
inline fields and side heads. Array elements have their own budget. -/
theorem Measured.storage_le_iff (f : Measured t) (n : Nat) :
    f.representation.access.storage.span ≤ n ↔
      ∃ k, k + f.side.size ≤ n ∧ f.request.Fits 0 (k * 256) := by
  rw [representation, Change.finish_size]
  exact Format.storage_le_iff f.tight n

/-- Repeated positions use their own measured format, including any
checked child indices and recursively converted side components. -/
def Measured.array (f : Measured t) : Measured (.array t) where
  toFormat := .direct _
  request := .empty
  tight := Request.Tight.empty
  change := Change.elements f.toFormat f.change

def Measured.child : Measured .u256 where
  toFormat := Format.child
  request := .scalar 64
  tight := Request.Tight.scalar 64
  change := .same

def Members.nil : Members [] :=
  ⟨.nil, [], .nil, .same⟩

def Members.cons (f : Measured t) (fs : Members ts) : Members (t :: ts) :=
  ⟨.cons f.toFormat fs.fields, f.request :: fs.requests, .cons f.tight fs.tight,
    .cons f.change fs.change⟩

def Members.tuple (fs : Members ts) (names : List String) : Measured (.tuple ts names) where
  toFormat := fs.fields.tuple names
  request := Request.sequence fs.requests
  tight := fs.tight.sequence
  change := fs.change

def Members.sum (fs : Members ts) (names : List String) (label : String) :
    Measured (.sum ts names label) where
  toFormat := fs.fields.sum names label
  request := Request.sum fs.requests
  tight := fs.tight.sum names label
  change := Change.sum fs.fields fs.change names label

/-- A variable group occupies the same space as two checked child
indices. Its endpoints are part of the surrounding product or sum. -/
def Measured.children : Measured (.tuple [.u256, .u256]) :=
  Members.tuple (.cons .child (.cons .child .nil)) []

def Measured.indexed (m : Measured t) : Indexed t :=
  if h : Lane.Shareable m.toFormat then .shared (Lane.of m.toFormat h)
  else .whole m.representation.access

end Omegyu.Std.Packing
