import Omegyu.Dsl.Box.Layer
import Omegyu.Std.Storage.Packing.Measured

/-!
# Postorder nodes of an inductive value

A node can name only earlier nodes in its own arena. A cursor reads one
node at a time, whether the backing store is an array argument or a list
in storage. A fold evaluates the algebra once per node, in dependency order.
-/

namespace Omegyu.Box

variable {V : Ty → Type} {τ σ : Ty}

/-- A DSL constructor appends its children and then the node itself.
Flatten once at elaboration time. Dynamic payloads remain expressions. -/
abbrev Builder (V : Ty → Type) (τ : Ty) := Plan (Expr V τ)

/-- A builder's result sort stays in its type until the parent
collects its child plans. The marker has no runtime representation. -/
structure TypedBuilder (V : Ty → Type) (τ : Ty) (α : Type) where
  plan : Builder V τ

def build (builder : Builder V τ) : Expr V (.array τ) :=
  Expr.ofList (builder.finish #[]).toList

/-- A source supports random access. The bound is the number of valid
nodes at the time the traversal starts. -/
structure Source (V : Ty → Type) (τ : Ty) where
  count : Expr V .u256
  read : Expr V .u256 → Code V (Expr V τ)

def memory (xs : Expr V (.array τ)) : Source V τ :=
  ⟨.un .count xs, fun i => val (.bin .item xs i)⟩

/-- Traversals use logical indices even when multiple nodes share a word. -/
def stored (m : Std.Packing.Measured τ) (xs : Ref V (.list m.indexed.storage)) :
    Code V (Source V τ) := do
  return ⟨← xs.count.load, m.indexed.read xs⟩

/-- A cursor points to one node in a particular source. -/
structure Cursor (V : Ty → Type) (τ : Ty) where
  source : Source V τ
  index : Expr V .u256

def Source.root (s : Source V τ) : Code V (Cursor V τ) := do
  requireElse (.bin .lt (.const 0) s.count) (panicWith invalidTag)
  return ⟨s, ← val (.bin .sub s.count (.const 1))⟩

def Cursor.child (p : Cursor V τ) (i : Expr V .u256) : Code V (Cursor V τ) := do
  requireElse (.bin .lt i p.index) (panicWith invalidTag)
  return ⟨p.source, i⟩

/-- A checked half-open range into the prefix of a fold or a cursor.
The accessor chooses the observation, a subtree or its folded result. -/
structure Children (V : Ty → Type) (X : Type) where
  first : Expr V .u256
  length : Expr V .u256
  get : Expr V .u256 → Code V X

abbrev Span := Ty.tuple [.u256, .u256]

namespace Children

variable {X : Type}

/-- Check both ends before handing the children to an algebra. An
unused malformed range must still fail, including an empty one. -/
def checked (limit : Expr V .u256) (bounds : Expr V Span)
    (get : Expr V .u256 → Code V X) : Code V (Children V X) := do
  let first ← val (.get .here bounds)
  let stop ← val (.get (.there .here) bounds)
  requireElse (.bin .le first stop) (panicWith invalidTag)
  requireElse (.bin .le stop limit) (panicWith invalidTag)
  return ⟨first, ← val (.bin .sub stop first), get⟩

def «at» (xs : Children V X) (index : Expr V .u256) : Code V X := do
  let i ← val index
  requireElse (.bin .lt i xs.length) (panicWith 0x32)
  xs.get (← val (.bin .add xs.first i))

def fold (xs : Children V X) (init : α) (body : X → α → Code V α)
    {σ} [Expression V α σ] : Code V α :=
  forRange xs.length init fun i acc => do
    let child ← xs.get (← val (.bin .add xs.first i))
    body child acc

end Children

/-- A flat sum has exactly one result sort for each alternative.
The sort does not add a tag to either representation. -/
inductive Owners : List Ty → Type where
  | nil : Owners []
  | cons {t ts} (owner : Nat) (rest : Owners ts) : Owners (t :: ts)

namespace Owners

variable {all ts : List Ty} {ns : List String} {l : String}

def lookup : {ts : List Ty} → Owners ts → Nat → Option Nat
  | _, .nil, _ => none
  | _, .cons i _, 0 => some i
  | _, .cons _ rest, j + 1 => rest.lookup j

def ownerOf (o : Owners ts) (v : Choice ts) : Option Nat := o.lookup (Choice.index ts v)

/-- Specialize at the chosen sort before emitting code. The injection
keeps every comparison typed at the original sum. -/
def compareFrom (x : Expr V (.sum all ns l)) (target : Nat) :
    {ts : List Ty} → Owners ts → (∀ {t}, Member ts t → Member all t) → Expr V .bool
  | _, .nil, _ => .const false
  | _, .cons i rest, place =>
    let tail := compareFrom x target rest (fun m => place (.there m))
    if i == target then .or (.un (.is (place .here)) x) tail else tail

def accepts (o : Owners ts) (target : Nat) (x : Expr V (.sum ts ns l)) : Expr V .bool :=
  compareFrom x target o (fun m => m)

end Owners

/-- A recursive edge has two obligations. Its target is already in the
prefix, and the constructor at that index belongs to the target sort.
The latter is vacuous for a one-sort signature. -/
structure Scope (V : Ty → Type) where
  limit : Expr V .u256
  check : Option (Nat → Expr V .u256 → Code V Unit)

namespace Scope

def edge (s : Scope V) (target : Nat) (i : Expr V .u256) : Code V Unit := do
  requireElse (.bin .lt i s.limit) (panicWith invalidTag)
  if let some check := s.check then check target i

/-- Validate every member, including an interval ignored by the consumer. -/
def group {X : Type} (s : Scope V) (target : Nat) (bounds : Expr V Span)
    (get : Expr V .u256 → Code V X) : Code V (Children V X) := do
  let xs ← Children.checked s.limit bounds get
  if let some check := s.check then
    let _ ← forRange xs.length (Expr.const (τ := .unit) ()) fun j _ => do
      check target (.bin .add xs.first j)
      return .const ()
  return xs

end Scope

/-- A constructor test is specialized at generation time for each target. -/
abbrev Classifier (V : Ty → Type) (τ : Ty) :=
  Option (Nat → Expr V τ → Expr V .bool)

/-- A constructor table for a family may be used only after checking
the result sort of every constructor label at every starting index. -/
def Owners.certified {ts : List Ty} {ns : List String} {l : String} {X : Type}
    (o : Owners ts) (kind : X → Nat) (label : X → Nat → Choice ts)
    (_ : ∀ x base, o.ownerOf (label x base) = some (kind x)) :
    Classifier V (.sum ts ns l) := some o.accepts

def Source.scope (s : Source V τ) (test : Classifier V τ) (i : Expr V .u256) :
    Scope V :=
  ⟨i, test.map fun accepts target j => do
    requireElse (accepts target (← s.read j)) (panicWith invalidTag)⟩

def Source.expect (s : Source V τ) (test : Classifier V τ) (target : Nat) :
    Code V (Source V τ) := do
  if let some accepts := test then
    let p ← s.root
    requireElse (accepts target (← s.read p.index)) (panicWith invalidTag)
  return s

/-- One loop and constant auxiliary space for a streaming traversal. -/
def Source.walk (s : Source V τ) (init : α) (body : α → Cursor V τ → Code V α)
    {σ} [Expression V α σ] : Code V α :=
  forRange s.count init fun i acc => body acc ⟨s, i⟩

/-- Structural recursion with a result for each preceding node. Selecting
a child outside the result prefix fails before the algebra runs. -/
def Source.fold (s : Source V τ)
    (step : Expr V .u256 → Expr V τ → (Expr V .u256 → Code V (Expr V σ)) → Code V (Expr V σ)) :
    Code V (Expr V σ) := do
  let last ← s.root
  let results ← s.walk (Expr.const (τ := .array σ) []) fun acc p => do
    let x ← step p.index (← s.read p.index) fun i => val (.bin .item acc i)
    return .bin .snoc acc x
  val (.bin .item results last.index)

/-- Install each node once. Validation runs before the write. A revert
rolls back all preceding nodes. -/
def install (m : Std.Packing.Measured τ) (xs : Ref V (.list m.indexed.storage))
    (value : Expr V (.array τ))
    (test : Classifier V τ) (target : Nat)
    (validate : Scope V → Expr V τ → Code V Unit) : Code V Unit := do
  let source := memory (← val value)
  let _ ← source.root
  let _ ← source.expect test target
  m.indexed.install xs source.count fun i => do
    let node ← source.read i
    validate (source.scope test i) node
    return node

end Omegyu.Box
