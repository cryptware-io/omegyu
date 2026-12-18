import Omegyu.Lang.Ty

/-!
# One layer of a recursive value

A constructor exposes a finite ordered collection of positions and a
label. The label gets the first position's index when the layer is put
in an arena. The same fold works on host data and DSL builders. It
places the immediate children consecutively after all their descendants.
A variable number of children therefore needs just two endpoints.
-/

namespace Omegyu.Box

/-- `N` holds the nonrecursive data and references of one node.
`X` is the parameter at recursive positions. -/
structure Layer (N X : Type) where
  children : List X
  label : Nat → N

variable {N X Y Z : Type}

namespace Layer

def map (f : X → Y) (l : Layer N X) : Layer N Y :=
  ⟨l.children.map f, l.label⟩

/-- A constructor or a field with no recursive positions. -/
def pure (x : N) : Layer N X := ⟨[], fun _ => x⟩

/-- Apply a constructor to another field, retaining declaration order. -/
def ap (l : Layer (Y → Z) X) (r : Layer Y X) : Layer Z X :=
  ⟨l.children ++ r.children, fun start => l.label start (r.label (start + l.children.length))⟩

def one (x : X) : Layer U256 X := ⟨[x], BitVec.ofNat 256⟩

def many (xs : List X) : Layer (U256 × U256) X :=
  ⟨xs, fun i => (BitVec.ofNat 256 i, BitVec.ofNat 256 (i + xs.length))⟩

def relabel (f : Y → Z) (l : Layer Y X) : Layer Z X := ⟨l.children, f ∘ l.label⟩

/-- Sequence finite layers in order. The offset of the next label
advances by the number of children of this item. -/
def traverse {A : Type} (f : A → Layer N X) : List A → Layer (List N) X
  | [] => pure []
  | x :: xs => ((pure List.cons).ap (f x)).ap (traverse f xs)

end Layer

/-- A coalgebra with a well-founded measure, independent of the storage
format. Each of its finite collections may have a different cardinality. -/
structure Coalgebra (X N : Type) where
  project : X → Layer N X
  finite : ∃ rank : X → Nat, ∀ x, ∀ y ∈ (project x).children, rank y < rank x

abbrev Algebra (N Y : Type) := Layer N Y → Y

def Coalgebra.fold (c : Coalgebra X N) (alg : Algebra N Y) (x : X) : Y :=
  alg ⟨(c.project x).children.attach.map (fun y => c.fold alg y.val), (c.project x).label⟩
termination_by c.finite.choose x
decreasing_by exact c.finite.choose_spec x _ y.property

/-- The root is delayed until its siblings have emitted their subtrees. -/
abbrev Plan (N : Type) := Array N → Array N × N

namespace Plan

def gather : List (Plan N) → Array N → Array N → Array N × Array N
  | [], nodes, roots => (nodes, roots)
  | b :: bs, nodes, roots =>
    let (nodes, root) := b nodes
    gather bs nodes (roots.push root)

def algebra : Algebra N (Plan N) := fun l nodes =>
  let (body, roots) := gather l.children nodes #[]
  (body ++ roots, l.label body.size)

def finish (b : Plan N) (nodes : Array N) : Array N :=
  let (body, root) := b nodes
  body.push root

end Plan

def Coalgebra.emit (c : Coalgebra X N) (x : X) : Array N → Array N :=
  (c.fold Plan.algebra x).finish

/-- Every position must point into the already decoded prefix. -/
def readMany (nodes : Array X) (span : U256 × U256) : Option (List X) :=
  let lo := span.1.toNat
  let hi := span.2.toNat
  if lo ≤ hi ∧ hi ≤ nodes.size then some (nodes.extract lo hi).toList else none

def decode? (step : Array X → N → Option X) (nodes : List N) : Option X := do
  let values ← nodes.foldlM (fun xs node => do return xs.push (← step xs node)) #[]
  values.back?

end Omegyu.Box
