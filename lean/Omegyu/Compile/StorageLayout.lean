import Lean.Data.Json
import Omegyu.Lang.Contract

/-!
# Solidity storage layout JSON

The checked layout supplies the roots and their absolute slots. The descriptions
on references restore names and grouping erased by the executable shape.
Nested offsets are relative to their enclosing record.
-/

namespace Omegyu.Compile.StorageLayout

open Lean (Json)

/-- A physical type. Members carry their slot and byte offset within the type. -/
private inductive Node where
  | scalar (ty : Ty)
  | mapping (key : Ty) (value : Node)
  | array (elem : Node) (count : Option Nat)
  | packedList (elem : Ty)
  | record (name : String) (span : Nat) (members : List (String × Nat × Nat × Node))

private abbrev Member := String × Nat × Nat × Node

/-- Fixed bytes are left aligned in a DSL word. Small integers are right aligned. -/
private def byteOffset : Node → Nat
  | .scalar (.fixed n) => if n.val = 0 then 0 else 32 - n.val
  | _ => 0

private def member (label : String) (slot : Nat) (node : Node) : Member :=
  (label, slot, byteOffset node, node)

private def shifted (start : Nat) (fields : List Member) : List Member :=
  fields.map fun (n, s, b, t) => (n, start + s, b, t)

mutual
private def value : Ty → Node
  | .tuple ts ns => .record "Tuple" (Values.size ts) (values 0 ts ns)
  | .sum ts ns name =>
    let words := Ty.tagWords ts.length
    let tag := if words = 1 then Node.scalar .u256 else .array (.scalar .u256) (some words)
    .record (if name.isEmpty then "Sum" else name) (words + Values.size ts)
      (member "tag" 0 tag :: values words ts ns)
  | .wide n => .array (.scalar .u256) (some (n + 2))
  | .array t => if t.size = 0 then .scalar .u256 else .array (value t) none
  | .vector t n _ => .array (value t) (some n)
  | t => .scalar t

private def values (slot : Nat) : List Ty → List String → List Member
  | [], _ => []
  | t :: ts, ns =>
    let rest := values (slot + t.size) ts ns.tail
    if t.size = 0 then rest else member (ns.headD "") slot (value t) :: rest
end

mutual
private def raw : Shape → Node
  | .gap n => .record "" n []
  | .value t => value t
  | .prod a b => .record "Pair" (a.span + b.span)
      (component "fst" 0 a ++ component "snd" a.span b)
  | .map k v => .mapping k (raw v)
  | .list e => if e.span = 0 then .scalar .u256 else .array (raw e) none
  | .sum alts => .record "Sum" (1 + Shape.spans alts)
      (member "tag" 0 (.scalar .u256) :: alternatives 1 alts)

private def component (name : String) (start : Nat) (s : Shape) : List Member :=
  if s.span = 0 then [] else [member name start (raw s)]

private def alternatives (start : Nat) : List Shape → List Member
  | [] => []
  | a :: rest => component "" start a ++ alternatives (start + a.span) rest
end

/-- Solidity can only address whole bytes. Keep a bit-packed word intact
when its individual fields have no exact byte representation. -/
private def packed (name : String) (plan : Std.Packing) (fields : List (String × Ty)) : Node :=
  let parts := (fields.zip plan.fields).filter fun (_, b) => b.width != 0
  if parts.isEmpty || parts.any (fun (_, b) => b.offset % 8 != 0 || b.width % 8 != 0) then
    .scalar .u256
  else
    .record name 1 (parts.map fun ((label, ty), b) =>
      let raw := Ty.uint (Fin.ofNat 257 b.width)
      let scalar := match ty with
        | .address => if b.width = 160 then ty else raw
        | .int n => if b.width = n.val then ty else raw
        | .fixed n => if b.width = 8 * n.val then ty else raw
        | _ => raw
      (label, 0, b.offset / 8, .scalar scalar))

/-- Traverse the product spine once. Anonymous groups already carry offsets
relative to their enclosing record, so joining the tail needs no rebasing. -/
private def Node.slots : Node → Nat
  | .record _ n _ => n
  | .array t (some n) => n * t.slots
  | _ => 1

private def fields (start : Nat) : Node → List Member
  | .record "" _ ms => ms
  | .record _ _ [] => []
  | other => [member "" start other]

private def describe (start : Nat) : {s : Shape} → StorageInfo s → Node
  | s, .raw => raw s
  | _, .pinned _ info => describe start info
  | _, .field name info =>
    let t := describe 0 info
    .record "" t.slots (if t.slots = 0 then [] else [member name start t])
  | _, .record name info =>
    let t := describe 0 info
    .record name t.slots (fields 0 t)
  | _, .pair l r =>
    let a := describe start l
    let next := start + a.slots
    let b := describe next r
    .record "" (a.slots + b.slots) (fields start a ++ fields next b)
  | .map k _, .mapping v => .mapping k (describe 0 v)
  | _, .list v =>
    let t := describe 0 v
    if t.slots = 0 then .scalar .u256 else .array t none
  | _, .packedList t width =>
    let elem := match t with
      | .uint n | .int n => if width = n.val then t else .u256
      | .fixed n => if width = 8 * n.val then t else .u256
      | _ => if width % 8 = 0 then Ty.uint (Fin.ofNat 257 width) else .u256
    .packedList elem
  | _, .alt v vs =>
    let a := describe (start + 1) v
    let b := describe (start + a.slots) vs
    let tail := match b with
      | .record _ _ (_ :: ms) => ms
      | _ => []
    .record "" (a.slots + b.slots)
      (member "tag" start (.scalar .u256) :: fields (start + 1) a ++ tail)
  | _, .packed name plan ns _ =>
    match packed name plan ns with
    | .record "" n ms => .record "" n (shifted start ms)
    | t => t

private def descriptions {ι : Operand} : {τ : Ty} → Stmt Blank ι τ → List RootInfo
  | _, .load r => [⟨r.rootDecl, r.info⟩]
  | _, .store r _ => [⟨r.rootDecl, r.info⟩]
  | _, _ => []

private def roots (c : Contract) : List RootInfo :=
  let _ : BEq RootInfo := ⟨fun a b => a.decl == b.decl⟩
  c.layout.descriptions ++ c.gather descriptions

private def rootMembers (info : List RootInfo) (p : Placed) : List Member :=
  let label := (p.decl.name.splitOn ".").getLast?.getD p.decl.name
  if p.decl.shape.span = 0 then [] else
  let node := match info.find? (·.decl == p.decl) with
    | some r => describe 0 r.info
    | none => raw p.decl.shape
  match node with
  | .record _ _ ms => shifted p.base ms
  | t => [member label p.base t]

private structure Entry where
  id : String
  label : String
  bytes : Nat
  deriving Inhabited

private structure Catalog where
  contract : String
  next : Nat := 1
  types : Std.TreeMap String Json := {}
  structs : Std.HashMap String Entry := {}

private abbrev Build := StateM Catalog

private def fresh : Build Nat := do
  let n := (← get).next
  modify fun s => { s with next := n + 1 }
  return n

private def register (id label encoding : String) (bytes : Nat)
    (extra : List (String × Json) := []) : Build Entry := do
  let spec := Json.mkObj ([("encoding", .str encoding), ("label", .str label),
    ("numberOfBytes", .str (toString bytes))] ++ extra)
  modify fun s => { s with types := s.types.insert id spec }
  return ⟨id, label, bytes⟩

private def scalar (t : Ty) : Build Entry := do
  match t with
  | .bytes | .string => register s!"t_{t.abiName}_storage" t.abiName "bytes" 32
  | _ =>
    let (name, width) := match t with
      | .uint n | .int n =>
        if n.val = 0 || n.val % 8 != 0 then ("uint256", 32) else (t.abiName, n.val / 8)
      | .address => ("address", 20)
      | .bool => ("bool", 1)
      | .fixed n => if n.val = 0 then ("uint256", 32) else (t.abiName, n.val)
      | _ => ("uint256", 32)
    register ("t_" ++ name) name "inplace" width

private abbrev Row := String × Nat × Nat × Entry

private def row (spec : Row) : Build Json := do
  let (label, slot, offset, ref) := spec
  return Json.mkObj [("astId", Lean.toJson (← fresh)), ("contract", .str (← get).contract),
    ("label", .str label), ("offset", Lean.toJson offset), ("slot", .str (toString slot)),
    ("type", .str ref.id)]

private def structureType (name : String) (span : Nat) (members : List Row) : Build Entry := do
  let key := (Lean.toJson (name, span, members.map fun (s, n, b, t) => (s, n, b, t.id))).compress
  if let some e := (← get).structs[key]? then return e
  let id := s!"t_struct({name}){← fresh}_storage"
  let owner := ((← get).contract.splitOn ":").getLast?.getD ""
  let rows ← members.mapM row
  let e ← register id s!"struct {owner}.{name}" "inplace" (32 * span)
    [("members", .arr rows.toArray)]
  modify fun s => { s with structs := s.structs.insert key e }
  return e

/-- A one-field struct retains a whole-slot stride when the physical
layout requires it. Packed arrays have the scalar type as their base. -/
private def sequenceType (elem : Entry) (offset : Nat) (count : Option Nat)
    (shared := false) : Build Entry := do
  let base ← if !shared && (elem.bytes ≤ 16 || offset != 0) then
      structureType "Element" 1 [("value", 0, offset, elem)]
    else pure elem
  let len := count.map toString
  let id := s!"t_array({base.id}){len.getD "dyn"}_storage"
  let label := s!"{base.label}[{len.getD ""}]"
  let bytes := match count with
    | none => 32
    | some n => n * ((base.bytes + 31) / 32) * 32
  register id label (if count.isSome then "inplace" else "dynamic_array") bytes
    [("base", .str base.id)]

/-- A compound or dynamic mapping key is hashed as its encoded DSL words.
The corresponding Solidity key is the byte string of exactly those words. -/
private def keyType : Ty → Ty
  | .uint n => .uint n
  | .int n => .int n
  | .address => .address
  | .bool => .bool
  | .fixed n => .fixed n
  | _ => .bytes

private def emit : Node → Build Entry
  | .scalar t => scalar t
  | .mapping k v => do
    -- A mapping to a zero-word value has only its reserved root slot.
    if v.slots = 0 then return ← scalar .u256
    let key ← scalar (keyType k)
    let elem ← emit v
    let offset := byteOffset v
    let val ← if offset = 0 then pure elem else
        structureType "Element" 1 [("value", 0, offset, elem)]
    register s!"t_mapping({key.id},{val.id})" s!"mapping({key.label} => {val.label})"
      "mapping" 32 [("key", .str key.id), ("value", .str val.id)]
  | .array elem n => do sequenceType (← emit elem) (byteOffset elem) n
  | .packedList elem => do sequenceType (← scalar elem) 0 none true
  | .record name span ms => do
    let mut rows := #[]
    for _h : m in ms do
      let ref ← emit m.2.2.2
      let (label, slot, offset, _) := m
      let label := if label.isEmpty then s!"field{rows.size}" else label
      rows := rows.push (label, slot, offset, ref)
    structureType (if name.isEmpty then "Record" else name) span rows.toList
termination_by node => sizeOf node
decreasing_by
  all_goals simp_wf <;> try omega
  have := List.sizeOf_lt_of_mem _h
  rcases m with ⟨_, _, _, _⟩
  simp_all
  omega

private def render (info : List RootInfo) (ps : List Placed) (region : Region) : Build Json := do
  let mut rows := #[]
  for p in ps do
    if p.decl.region != region then continue
    for (name, slot, offset, node) in rootMembers info p do
      let label := if name.isEmpty then s!"field{rows.size}" else name
      rows := rows.push (← row (label, slot, offset, ← emit node))
  let types := (← get).types
  return Json.mkObj [("storage", .arr rows),
    ("types", if types.isEmpty then .null else Json.mkObj types.toList)]

/-- Each region has its own type table. Declaration ids are synthetic
and distinct across both tables, as there is no Solidity source AST. -/
def layouts (c : Contract) : Json × Json :=
  let info := roots c
  let initial : Catalog := { contract := s!"{c.name}.lean:{c.name}" }
  let (persistent, done) := (render info c.layout.placed .persistent).run initial
  let transient := (render info c.layout.placed .transient).run' { initial with next := done.next }
  (persistent, transient)

end Omegyu.Compile.StorageLayout
