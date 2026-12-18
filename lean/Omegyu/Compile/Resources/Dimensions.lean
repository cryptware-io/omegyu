import Omegyu.Compile.Resources.Domain

/-!
# Building a size domain from an ABI signature

A piece consumes its own encoding. Products and repetitions use the
same head and tail cursors. Offsets are relative to the enclosing
tuple, including the implicit tuple after an array's length word.
-/

namespace Omegyu.Resources

/-- One specification per field. A repeated field contributes its sum
across all elements. The interval applies to each occurrence separately. -/
inductive Bound where
  | skip
  | size (span : Span)
  | fields (bounds : List Bound)
  | each (maximum : Span) (element : Bound)
  deriving Repr

def Bound.exact (n : Nat) : Bound := .size (.exact n)
def Bound.between (lo hi : Nat) : Bound := .size (.between lo hi)

instance (n : Nat) : OfNat Bound n := ⟨.size n⟩
instance : Coe Nat Bound := ⟨fun n => .size n⟩

inductive Bounds where
  | one (maximum : Span)
  | args (fields : List Bound)
  deriving Repr

def Bounds.exact (n : Nat) : Bounds := .one (.exact n)
def Bounds.between (lo hi : Nat) : Bounds := .one (.between lo hi)

instance (n : Nat) : OfNat Bounds n := ⟨.one n⟩
instance : Coe Nat Bounds := ⟨fun n => .one n⟩

mutual
def Bound.arity : Bound → Nat
  | .skip => 0
  | .size _ => 1
  | .fields fields => arities fields
  | .each _ child => 1 + child.arity
def arities : List Bound → Nat
  | [] => 0
  | b :: bs => b.arity + arities bs
end

abbrev Bounds.arity : Bounds → Nat
  | .one _ => 1
  | .args bs => arities bs

structure Layout where
  units : List Units
  walk : Walk (Option Nat)

namespace Layout

private def offset (word : Nat) : Nat := 4 + 32 * word

private def read (coord pos : Nat) (u : Units) (maximum : Span) : Walk Nat :=
  if maximum.lo > maximum.hi then .fail "The minimum size exceeds the maximum."
  else if offset pos < 2^256 && maximum.hi < 2^256 then
    .read ⟨coord, BitVec.ofNat 256 (offset pos), u, maximum⟩ .done
  else .fail "Argument size or ABI offset exceeds one word."

private def pointer (head base start : Nat) : Walk Unit :=
  if base ≤ start && offset start < 2^256 && offset head < 2^256 then
    .expect (BitVec.ofNat 256 (offset head), BitVec.ofNat 256 (32 * (start - base))) (.done ())
  else .fail "ABI tail exceeds one address word."

private structure Piece where
  ty : Ty
  units : List Units
  body : Nat → Nat → Walk (Option Nat)

private structure Cursor where
  coord : Nat
  head : Nat
  tail : Option Nat

private def field (base : Nat) (p : Piece) (cursor : Cursor) : Walk Cursor := do
  let head := cursor.head + p.ty.headSize
  if !p.ty.dynamic then
    let _ ← p.body cursor.coord cursor.head
    return { cursor with head }
  if p.units.isEmpty then return { cursor with head, tail := none }
  let some start := cursor.tail
    | .fail "A later ABI tail needs the sizes of earlier dynamic fields. Bound them with .each or .fields."
  pointer cursor.head base start
  let tail ← p.body cursor.coord start
  return { cursor with head, tail }

private def product (ty : Ty) (fields : List Piece) (tag : Nat) : Piece :=
  ⟨ty, fields.flatMap (·.units), fun coord base => do
    let head := base + tag
    let tail := head + Values.headSize (fields.map (·.ty))
    let endPos ← fields.foldlM (fun s p => do
      let next ← field base p s
      return { next with coord := s.coord + p.units.length }) ⟨coord, head, some tail⟩
    return endPos.tail⟩

private def repeatBody (item : Piece) (coord base n : Nat) : Walk (Option Nat) := do
  let head := base + n * item.ty.headSize
  if item.units.isEmpty then return if item.ty.dynamic && n != 0 then none else some head
  let pos ← (List.range n).foldlM (fun s _ => field base item s) ⟨coord, base, some head⟩
  return pos.tail

private def ignored (ty : Ty) : Piece := ⟨ty, [], fun _ _ => .done none⟩

private def array (item : Piece) (maximum : Span) : Piece :=
  ⟨.array item.ty, .count :: item.units, fun i w => do
    let n ← read i w .count maximum
    repeatBody item (i + 1) (w + 1) n⟩

private def count (ty : Ty) (maximum : Span) : Except String Piece := do
  match ty with
  | .uint _ => return ⟨ty, [.count], fun i w => do
      let _ ← read i w .count maximum
      return some (w + 1)⟩
  | .bytes | .string => return ⟨ty, [.words], fun i w => do
      let words ← read i w .words maximum
      return some (w + 1 + words)⟩
  | .array a => return array (ignored a) maximum
  | _ => throw s!"{ty.abiName} needs .skip, .fields or .each."

mutual
private def compile (ty : Ty) : Bound → Except String Piece
  | .skip => .ok (ignored ty)
  | .size n => count ty n
  | .fields fields => do
    match ty with
    | .tuple ts _ => return product ty (← members ts fields) 0
    | .sum ts _ _ => return product ty (← members ts fields) (Ty.tagWords ts.length)
    | .vector a n _ =>
      unless fields.length = n do throw s!"Fixed array has length {n}."
      return product ty (← members (fields.map fun _ => a) fields) 0
    | _ => throw s!"Expected a tuple, sum or fixed array for .fields, got {ty.abiName}."
  | .each maximum child => do
    match ty with
    | .array a => return array (← compile a child) maximum
    | _ => throw s!"Expected a dynamic array for .each, got {ty.abiName}."
private def members : List Ty → List Bound → Except String (List Piece)
  | [], [] => .ok []
  | ty :: ts, spec :: rest => do return (← compile ty spec) :: (← members ts rest)
  | _, _ => .error "Provide one bound per ABI field. Use .skip for unmeasured fields."
end

def single (m : Measure) (maximum : Span) : Layout :=
  ⟨[m.units], m.pointers.foldr Walk.expect
    (.read ⟨0, m.offset, m.units, maximum⟩ (fun _ => .done none))⟩

def derive (sig : Sig) (bounds : Bounds) (parameter : Parameter) : Except String Layout := do
  match bounds with
  | .one n =>
    unless n.lo ≤ n.hi do throw "The minimum size exceeds the maximum."
    unless n.hi < 2^256 do throw "Maximum exceeds one word."
    return single (← parameter.resolve sig) n
  | .args bs =>
    unless parameter matches .auto do throw "Use .args or a single parameter selection."
    let root := product (.tuple sig.params) (← members sig.params bs) 0
    unless !root.units.isEmpty && root.units.length = bounds.arity do
      throw "Select at least one input size."
    return ⟨root.units, root.body 0 0⟩

end Layout
end Omegyu.Resources
