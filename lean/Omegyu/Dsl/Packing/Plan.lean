import Lean.Meta.Eval
import Omegyu.Dsl.Deriving.Basic
import Omegyu.Dsl.Packing.Order
import Omegyu.Std.Storage.Packing.Generic

/-!
# Mixed explicit and automatic bit positions

Reserve pinned fields first. Visit automatic fields once in declaration
order. Split the resulting layout only between disjoint sets of words.
The generated groups and their projections check every proposed offset.
-/

namespace Omegyu.Deriving

open Lean Elab Command Meta Term
open Omegyu.Std.Packing

namespace PackedRecord

/-- Reading a closed value type only proposes a layout. The generated
terms must check against the original type and its format. -/
private unsafe def evalTypeUnsafe (t : Lean.Expr) : TermElabM Ty := evalExpr Ty (mkConst ``Ty) t

@[implemented_by evalTypeUnsafe]
private opaque evalType (t : Lean.Expr) : TermElabM Ty

structure Member where
  index : Nat
  field : Field
  ty : Term
  native : Bool
  own : Bool
  space : Reservation.Space
  scalar : Option (Fin 257)
  pin : Option Nat
  binding : Option Term
  deriving Inhabited

structure PlacedMember extends Member where
  start : Nat
  stop : Nat
  deriving Inhabited

structure Chunk where
  first : Nat
  limit : Nat
  members : Array PlacedMember
  deriving Inhabited

/-- A field already using the minimum number of words and sharing none
of them keeps its ordinary typed reference. -/
def Chunk.direct (c : Chunk) : Bool :=
  c.members.size = 1 && c.members[0]!.own

/-- Preserve an independent handle for a mapping, growable list, a
record with addressable members or a placed root. -/
private def independent (i : Nat) (ctor : Name) (f : Field)
    (pin : Option Nat := none) : TermElabM Member := do
  storableField ctor f
  let span ← fieldSpan f
  return ⟨i, f, f.stx, true, true, .independent span, none, pin, none⟩

/-- A replaceable value can be read and assigned as a whole. A mutable
record supplies its own binding for sharing a block with its neighbors. -/
def valueType? (t : Lean.Expr) : TermElabM (Option Lean.Expr) := do
  let shape ← mkFreshExprMVar (mkConst ``Shape)
  let store ← mkFreshExprMVar storeType
  let some inst ← synthInstance? (mkApp3 (mkConst ``Storable) t shape store) | return none
  let codec := mkApp4 (mkConst ``Storable.inlineValue) t (← instantiateMVars shape)
    (← instantiateMVars store) inst
  unless (← whnf codec).isAppOf ``Option.some do return none
  let τ ← mkFreshExprMVar (some (mkConst ``Ty))
  let some _ ← synthInstance? (mkApp2 (mkConst ``Value) t τ) | return none
  return some (← instantiateMVars τ)

private def addressable? (i : Nat) (f : Field) (pin : Option Nat) :
    TermElabM (Option Member) := do
  let shape ← mkFreshExprMVar (mkConst ``Shape)
  let store ← mkFreshExprMVar storeType
  let some inst ← synthInstance? (mkApp3 (mkConst ``Storable) f.type shape store) | return none
  let option := mkApp4 (mkConst ``Binding.type?) f.type (← instantiateMVars shape)
    (← instantiateMVars store) inst
  let result ← whnf option
  unless result.isAppOf ``Option.some do return none
  let τ ← evalType result.appArg!
  let format := layout τ
  unless Image.empty format.side do return none
  let k ← `(Omegyu.Binding.of $f.stx rfl)
  let ty ← `(Omegyu.Binding.ty $k)
  return some ⟨i, f, ty, false, pin.isNone, .value τ, scalarWidth τ, pin, some k⟩

private def classify (i : Nat) (ctor : Name) (f : Field) : TermElabM Member := do
  let mut pin := none
  let mut t := f.type
  if t.isAppOf ``AtSlot || t.isAppOf ``AtNamespace then
    let args := t.getAppArgs
    unless ← isDefEq args[2]! (mkConst ``Region.persistent) do
      throwError "{f.name} inherits its enclosing region. Choose transient storage at the root"
    let base ← whnf args[0]!
    let offset ← if t.isAppOf ``AtNamespace then do
        let .lit (.strVal label) := base | throwError "could not compute the namespace of {f.name}"
        pure (Layout.namespaceSlot label)
      else do
        let some pos ← getNatValue? base | throwError "could not compute the slot offset of {f.name}"
        pure pos
    t := args[1]!
    return ← independent i ctor { f with type := t, stx := ← delab t } (some (256 * offset))
  if t.isAppOf ``AtBit then
    let some pos ← getNatValue? (← whnf t.getAppArgs[0]!)
      | throwError "could not compute the bit offset on {f.name}"
    pin := some pos
    t := t.getAppArgs[1]!
  let some type ← valueType? t | do
    let field ← if pin.isSome then pure { f with type := t, stx := ← delab t } else pure f
    if let some m ← addressable? i field pin then return m
    if pin.isSome then
      throwError "{f.name} needs an inline layout for AtBit. Use AtSlot for an independent base"
    return ← independent i ctor f
  let stx ← delab t
  let ty ← `(Omegyu.Ty.of $stx)
  let τ ← evalType type
  let format := layout τ
  let own := pin.isNone && format.storage.size >= τ.size
  unless Image.empty format.side do
    if pin.isSome then throwError "{f.name} has separate storage and cannot be pinned with AtBit"
    if own && !improves τ then return ← independent i ctor f
    let ty ← mkAppM ``Compact #[t]
    return ← independent i ctor { f with type := ty, stx := ← `(Omegyu.Compact $stx) }
  return ⟨i, { f with type := t, stx }, ty, false, own, .value τ, scalarWidth τ, pin, none⟩

/-- A record with an independent interior can still offer an inline
prefix or suffix. Explicit placements keep their own base. -/
def relocatable (chunks : Array Chunk) : Bool :=
  let ms := chunks.flatMap (·.members)
  ms.all (fun m => m.pin.isNone) &&
    !ms.isEmpty && (ms[0]!.space.first.val < 256 || ms.back!.stop % 256 != 0)

/-- Normalize the source annotations independently of physical grouping.
Keep the original declaration order and the stored types. -/
def declaration (info : Info) : TermElabM Info := do
  let ctor := info.ctors[0]!
  let fields ← ctor.fields.mapM fun f => do
    unless f.placed do return f
    let (type, anchor, namespaceLabel) ← placement f.name f.type
    return { f with type, stx := ← delab type, anchor, namespaceLabel }
  return { info with ctors := #[{ ctor with fields }] }

/-- Traverse nested fragments when an automatic member contributes
more than one independently addressable piece. -/
def expands (chunks : Array Chunk) : TermElabM Bool := do
  for m in chunks.flatMap (·.members) do
    if m.native && m.pin.isNone then
      let test ← mkAppOptM ``Generic.expands #[some m.field.type, none, none, none]
      if (← whnf test).isConstOf ``Bool.true then return true
  return false

private def positions (ms : List Member) : TermElabM (List PlacedMember) := do
  let mut fixed := []
  for m in ms do
    if let some start := m.pin then
      if start % 256 + m.space.first.val > 256 then
        throwError "{m.field.name} at bit {start} would cross a slot boundary"
      fixed := (⟨m, start, m.space.stop start⟩ : PlacedMember) :: fixed
  let reserved := fixed.map fun a => (⟨a.start, a.stop⟩ : Reservation.Interval)
  let auto := Reservation.plan Member.space reserved (ms.filter (·.pin.isNone))
  let all := auto.foldl (fun placed (m, a) => ⟨m, a.start, a.stop⟩ :: placed) fixed
  let sorted := all.mergeSort fun a b =>
    decide (a.start < b.start ∨ a.start = b.start ∧ a.index ≤ b.index)
  let mut end_ := 0
  for a in sorted do
    if a.start < end_ && a.start != a.stop then throwError "{a.field.name} overlaps a packed field"
    end_ := max end_ a.stop
  return sorted

private def chunks (ms : List PlacedMember) : Array Chunk := Id.run do
  let mut result := #[]
  for a in ms do
    let first := a.start / 256
    let last := slots a.stop
    if let some b := result.back? then
      if first < b.limit then
        result := result.pop.push { b with limit := max b.limit last, members := b.members.push a }
        continue
    result := result.push (⟨first, last, #[a]⟩ : Chunk)
  return result

private def advise (name : Name) (ms : List Member) : TermElabM Unit := do
  let items : List Order.Item := ms.map fun m =>
    ⟨m.field.name.getString!, m.space.stop, m.scalar.map Fin.val⟩
  if let some out := Order.suggest items then
    let order := String.intercalate ", " (out.map (·.name))
    logWarning <| m!"{name} uses {Order.count items} slots for packed fields. " ++
      m!"An optimal order uses {Order.count out} slots: {order}. Declaration order was kept."

def plan (info : Info) : TermElabM (Array Chunk) := do
  let ctor := info.ctors[0]!
  let members ← ctor.fields.mapIdxM fun i f => classify i ctor.name f
  let ms := members.toList
  let groups := chunks (← positions ms)
  if ms.all (·.pin.isNone) then
    let mut run := []
    for m in ms do
      if m.native then
        advise info.name run.reverse
        run := []
      else run := m :: run
    advise info.name run.reverse
  return groups

end PackedRecord
end Omegyu.Deriving
