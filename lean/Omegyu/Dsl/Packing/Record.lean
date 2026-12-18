import Omegyu.Dsl.Packing.Plan
import Omegyu.Std.Storage.Packing.Generic.Projection

/-!
# Storage projection generation

Use the same checked block and member indices for the state interpretation
and the executable projections. Private blocks have no neighbors to keep
and can use a direct store of the complete image.
-/

namespace Omegyu.Deriving

open Lean Elab Command Meta Term

/-- A field's type, its handle on a standalone block, and how the same
handle can be bound inside an enclosing value. -/
private structure Accessor where
  handle : Term
  store : Term
  components : Term
  deriving Inhabited

private def Accessor.join (a b : Accessor) : MacroM Accessor := do
  return ⟨← `(Prod $a.handle $b.handle), ← `(Prod.mk $a.store $b.store),
    ← `(Omegyu.Components.pair $a.components $b.components)⟩

/-- Relate both sets of public projections to all the typed columns.
The statement takes its field order from the source constructor. -/
private def projectionLaw (info : Info) (view handle : Term)
    (condition : Option (Ident × Term) := none) : MacroM Command := do
  let mut binders := (← info.implicits) ++ (← info.storables)
  let mut handle := handle
  let mut plan ← `(Omegyu.StoragePlan.resolved (α := $(info.applied)))
  if !info.opens.isEmpty || condition.isSome then
    let inst := info.within `instStorable
    let mut args := info.args
    for t in info.opens, i in [:info.opens.size] do
      args := args.push (← `(Omegyu.StoragePlan.resolved (α := $t)
        (σ := $(nth "σ" i)) (S := $(nth "S" i))))
    plan ← `(@$inst:ident $args*)
  let value := mkIdent `value
  let ref := mkIdent `ref
  let mut values ← `(())
  let mut handles ← `(())
  for f in info.ctors[0]!.fields do
    let get := mkCIdent (info.name ++ f.name)
    let field := info.within (`At ++ f.name)
    values ← `(Prod.mk ($get $value) $values)
    handles ← `(Prod.mk ($field $ref) $handles)
  let mut proof ← `(⟨_, rfl, fun _ => rfl, fun _ => rfl⟩)
  if let some (h, ok) := condition then
    binders := binders.push (← `(bracketedBinder| ($h : $ok)))
    handle := apply handle #[h]
    proof ← `(by
      apply Omegyu.Std.Packing.Generic.Projection.Agrees.checked $h
      exact $proof)
  let law := info.within (`Groups ++ `projections)
  `(command| theorem $law $binders* :
      Omegyu.Std.Packing.Generic.Projection.Agrees $view $plan $handle
        (fun $value => $values) (fun $ref => $handles) := $proof)

/-- The observation of one physical column. Primitive values can
keep a direct focus, share a checked part, or use their own storage
instance. Both the host and executable projection follow one path. -/
private inductive Access where
  | native (type : Term)
  | whole (binding : Term)
  | shared (binding part : Term)

private def physicalLaw (info : Info) (shape : Term) (count : Nat)
    (fields : Array (Nat × Access)) : MacroM Command := do
  let mut view ← `(Omegyu.Std.Packing.Generic.Projection.empty (σ := $shape))
  for (i, access) in fields do
    let path ← component (fun p => `(Omegyu.Std.Packing.Generic.Location.left $p))
      (fun p => `(Omegyu.Std.Packing.Generic.Location.right $p))
      (← `(Omegyu.Std.Packing.Generic.Location.root)) count i
    view ← match access with
      | .native type => `(Omegyu.Std.Packing.Generic.Projection.native $view $type $path)
      | .whole b => `(Omegyu.Std.Packing.Generic.Projection.whole $view $b $path)
      | .shared b part => `(Omegyu.Std.Packing.Generic.Projection.shared $view $b $part $path)
  let args := if info.params.isEmpty then info.args else info.args.push shape
  projectionLaw info view (apply (info.within `At) args)

/-- Independent fields already carry a physical product index. -/
def independentCommands (info : Info) (order : RecordOrder) (pinned := false) :
    MacroM (Array Command) := do
  let fields := (order.indices.zip info.ctors[0]!.fields).map fun (i, f) =>
    (i, Access.native f.stx)
  let law ← physicalLaw info order.shape order.count fields
  return (← storableStruct info order pinned).push law

/-- Balance the product and construct the corresponding field paths.
The state decoder and the getters use the very same paths. -/
private def accessors (xs : Array (Accessor × Term)) (base : Term) :
    MacroM (Accessor × Array Term × Term) := do
  if xs.size ≤ 1 then return (xs[0]!.1, #[base], xs[0]!.2)
  let mid := xs.size / 2
  let (l, ls, x) ← accessors (xs.extract 0 mid) (← `(Prod.fst $base))
  let (r, rs, y) ← accessors (xs.extract mid xs.size) (← `(Prod.snd $base))
  return (← l.join r, ls ++ rs, ← `(Prod.mk $x $y))
termination_by xs.size
decreasing_by all_goals simp; omega

private def recordCommands (info : Info) (shape ofShape desc : Term)
    (members : Array Accessor) (condition : Option (Ident × Term) := none) :
    MacroM (Array Command) := do
  let ctor := info.ctors[0]!
  let impl ← info.implicits
  let opens ← info.storables
  let at_ := info.within `At
  let atOf := apply at_ info.args
  let V := mkIdent `V
  let s := mkIdent `s
  let fields := ctor.fields.map fun f => apply (mkCIdent (info.name ++ f.name)) #[s]
  let named ← (members.zip ctor.fields).mapM fun (a, f) => do
    let key := quote f.name.getString!
    return { a with components := ← `(Omegyu.Components.field $key $a.components) }
  let (combined, paths, unpack) ← accessors (named.zip fields) s
  let mut extra := #[]
  let mut inferred := #[]
  let mut place := atOf
  if let some (h, ok) := condition then
    extra := #[← `(bracketedBinder| ($h : $ok))]
    inferred := #[← `(bracketedBinder| {$h : $ok})]
    place := apply atOf #[h]
  let handle ← `(command| def $at_ $(← info.explicits)* $opens* $extra* ($V : Omegyu.Ty → Type) :
      Type := $combined.handle)
  let mut getters := #[]
  for f in ctor.fields, a in members, path in paths do
    getters := getters.push (← `(command|
      @[evm_simp] def $(info.within (`At ++ f.name)) $impl* $opens* $inferred* {$V : Omegyu.Ty → Type}
          ($s : $(apply place #[V])) : $a.handle := $path))
  let binding ← `(some (Omegyu.Components.record (fun $s => $(apply (mkCIdent ctor.name) paths))
    (fun $s : $(info.applied) => $unpack) (fun _ => rfl) $combined.components))
  let store ← `(fun $s => $combined.store)
  if let some (h, ok) := condition then
    let data ← `(({ ofShape := $ofShape, info := $desc, store := $store } :
      Omegyu.StorageData $(info.applied) $shape $place))
    let body ← `(if $h:ident : $ok then Omegyu.StoragePlan.accept $data else Omegyu.StoragePlan.reject)
    return #[handle, ← storagePlan info body] ++ getters
  let pinned := ctor.fields.any (·.anchor.isSome)
  let parts ← if pinned then `(none) else pure binding
  let instances ← storableInstances info shape atOf ofShape desc (some (store, parts))
    (pinned := pinned)
  return #[handle] ++ instances ++ getters

/-- Connect a proposed independent base to the original annotation.
The address of an enclosing record is added by the enclosing handle. -/
private def slotPosition (info : Info) (i : Nat) (actual : Term) : TermElabM Command := do
  let f := info.ctors[0]!.fields[i]!
  let request ← delab f.type.getAppArgs[0]!
  let slot ← if f.type.isAppOf ``AtNamespace then `(Omegyu.Layout.namespaceSlot $request)
    else pure request
  let position := info.within (`Positions ++ f.name)
  `(command| theorem $position : $actual = $slot := by decide +kernel)

/-- An all-direct record uses the same placements as a packed record.
Keep the ordinary projection laws and the explicit table of bases. -/
def relative (info : Info) (chunks : Array PackedRecord.Chunk) : TermElabM (Array Command) := do
  let ctor := info.ctors[0]!
  let layout := info.within `offsets
  let mut fields := ctor.fields
  let mut indices := Array.replicate fields.size 0
  let mut placements := #[]
  let mut positions := #[]
  let mut adjacent := true
  let mut limit := 0
  for chunk in chunks, i in [:chunks.size] do
    let m := chunk.members[0]!
    let f := m.field
    let shape ← liftMacroM f.shape
    let name := quote (toString f.name)
    placements := placements.push (← `((⟨⟨$name, .persistent, $shape⟩,
      $(quote chunk.first)⟩ : Omegyu.Placed)))
    if m.pin.isSome then
      let actual ← `(Omegyu.Placed.base (List.get (Omegyu.Layout.placed $layout)
        ⟨$(quote i), by decide⟩))
      positions := positions.push (← slotPosition info m.index actual)
    fields := fields.set! m.index f
    indices := indices.set! m.index (2 * i + 1)
    adjacent := adjacent && i == m.index && chunk.first == limit
    limit := chunk.limit
  let plan ← `(command| def $layout : Omegyu.Layout := { placed := [$placements,*] })
  let record := info.within `recordShape
  let inner := { info with ctors := #[{ ctor with fields }] }
  if adjacent then
    let order ← liftMacroM (inOrder inner.ctors[0]!)
    let shape ← `(command| def $record : Omegyu.Shape :=
      let xs := Omegyu.Layout.placed $layout
      let _ : xs = Omegyu.Layout.place 0 0 (List.map Omegyu.Placed.decl xs) := rfl
      $order.shape)
    return #[plan, shape] ++ positions ++ (← liftMacroM (independentCommands inner order (pinned := true)))
  let shape ← `(command| def $record : Omegyu.Shape := Omegyu.Layout.record $layout)
  let order : RecordOrder := ⟨record, indices, 2 * fields.size + 1⟩
  return #[plan, shape] ++ positions ++ (← liftMacroM (independentCommands inner order (pinned := true)))

def packedCommands (info : Info) (chunks : Array PackedRecord.Chunk) : TermElabM (Array Command) := do
  let ctor := info.ctors[0]!
  let movable := PackedRecord.relocatable chunks
  let mut members : Array Accessor := Array.replicate ctor.fields.size default
  let mut cmds := #[]
  let mut shapes := #[]
  let mut descriptions := #[]
  let mut slots := 0
  let mut indices := #[]
  let single := chunks.size = 1 && chunks[0]!.first = 0
  for chunk in chunks, i in [:chunks.size] do
    if chunk.first > slots then
      shapes := shapes.push (← `(Omegyu.Shape.gap $(quote (chunk.first - slots))))
      descriptions := descriptions.push (← `(Omegyu.StorageInfo.raw))
    indices := indices.push shapes.size
    slots := chunk.limit
    if chunk.direct then
      let m := chunk.members[0]!
      let f := m.field
      if movable && !m.native && m.binding.isNone then
        shapes := shapes.push (← `(Omegyu.Shape.value $m.ty))
        descriptions := descriptions.push
          (← `(Omegyu.StorageInfo.field $(quote f.name.getString!) Omegyu.StorageInfo.raw))
        continue
      shapes := shapes.push (← `(Omegyu.Shape.of $f.stx))
      descriptions := descriptions.push (← `(Omegyu.StorageInfo.field
        $(quote f.name.getString!) (Omegyu.StorageInfo.of $f.stx)))
      continue
    let group := info.within (`Groups ++ (nth "block" i).getId)
    let mut parts := #[]
    for m in chunk.members do
      let start := quote (m.start - chunk.first * 256)
      parts := parts.push (← `((⟨$start, $(quote (m.stop - m.start))⟩ : Omegyu.Std.Bits)))
    let count := chunk.limit - chunk.first
    cmds := cmds.push (← `(command| def $group : Omegyu.Std.Packing.Group :=
      { count := $(quote count), parts := [$parts,*] }))
    shapes := shapes.push (← `(Omegyu.Shape.value
      (Omegyu.Std.Packing.Block.ty (Omegyu.Std.Packing.Group.block $group))))
    if count = 1 then
      let plan := if single then info.within `packing
        else info.within (`Groups ++ (nth "packing" i).getId)
      cmds := cmds.push (← `(command| def $plan := Omegyu.Std.Packing.Group.word $group rfl))
      let fields ← chunk.members.mapM fun m => do
        `(($(quote m.field.name.getString!), $(m.ty)))
      let name := quote (if single then info.name.getString! else "")
      descriptions := descriptions.push
        (← `(Omegyu.StorageInfo.packed $name $plan [$fields,*] rfl))
    else
      descriptions := descriptions.push (← `(Omegyu.StorageInfo.raw))
  let n := shapes.size
  let shape ← liftMacroM (product shapes.toList)
  let x := mkIdent `x
  let s := mkIdent `s
  let V := mkIdent `V
  let mut args := Array.replicate ctor.fields.size (← `(()))
  let mut columns : Array (Nat × Nat × Access) := #[]
  for chunk in chunks, i in [:chunks.size] do
    let group := info.within (`Groups ++ (nth "block" i).getId)
    let ref ← liftMacroM (placeAt s n indices[i]!)
    let value ← liftMacroM (pairAt x n indices[i]!)
    if chunk.direct then
      let o := chunk.members[0]!
      let ty := o.field.stx
      if o.pin.isSome then
        let before ← liftMacroM (product (shapes.extract 0 indices[i]!).toList)
        cmds := cmds.push (← slotPosition info o.index (← `(Omegyu.Shape.span $before)))
      if movable && !o.native && o.binding.isNone then
        let decode ← `(Omegyu.ofVal (α := $ty))
        let b ← `(Omegyu.Binding.leaf $o.ty $decode)
        columns := columns.push (o.index, indices[i]!, .whole b)
        members := members.set! o.index ⟨
          ← `(Omegyu.ReadAs $V $ty (Omegyu.Focus $V $o.ty) Omegyu.Focus.load),
          ← `(Omegyu.Focus.direct $ref), ← `(Omegyu.Components.inline $b)⟩
        args := args.set! o.index (← `($decode $value))
      else
        columns := columns.push (o.index, indices[i]!, .native ty)
        members := members.set! o.index ⟨← `(Omegyu.Store $V $ty),
          ← `(Omegyu.Storable.store $ty $ref), ← `(Omegyu.Storable.components $ty)⟩
        args := args.set! o.index (← `(Omegyu.Storable.ofShape (α := $ty) $value))
      continue
    for m in chunk.members, j in [:chunk.members.size] do
      let f := m.field
      let proj := info.within (`Fields ++ f.name)
      let ty := m.ty
      let start := quote (m.start - chunk.first * 256)
      cmds := cmds.push (← `(command|
        def $proj : Omegyu.Std.Packing.Part.Total $group $ty :=
          { format := Omegyu.Std.Packing.layout $ty
            index := ⟨$(quote j), by decide⟩
            offset := $start
            total := Omegyu.Std.Packing.layout_total $ty }))
      if m.pin.isSome then
        -- Count actual preceding shapes, including gaps. Check the
        -- original annotation, independently of the proposed offset.
        let before ← liftMacroM (product (shapes.extract 0 indices[i]!).toList)
        let requested ← delab ctor.fields[m.index]!.type.getAppArgs[0]!
        let position := info.within (`Positions ++ f.name)
        cmds := cmds.push (← `(command|
          theorem $position :
              (Omegyu.Shape.span $before) * 256 +
                Omegyu.Std.Packing.Part.offset (Omegyu.Std.Packing.Part.Total.toPart $proj)
                  = $requested ∧
              $requested % 256 + Omegyu.Std.Packing.firstWidth $ty ≤ 256 := by decide))
      let part ← `(Omegyu.Focus.part $proj $ref)
      let data ← `(Omegyu.Std.Packing.Part.read (Omegyu.Std.Packing.Part.Total.toPart $proj) $value)
      if let some b := m.binding then
        columns := columns.push (m.index, indices[i]!, .shared b proj)
        let handle ← `(Omegyu.Store $V $f.stx)
        let store ← `(Omegyu.Binding.bind $b $part)
        members := members.set! m.index ⟨handle, store, ← `(Omegyu.Components.inline $b)⟩
        args := args.set! m.index (← `(Omegyu.Binding.decode $b $data))
        continue
      if !movable && chunk.members.size = 1 && m.pin.isNone then
        columns := columns.push (m.index, indices[i]!, .native (← `(Omegyu.Compact $f.stx)))
        members := members.set! m.index ⟨
          ← `(Omegyu.ReadAs $V $f.stx
            (Omegyu.Std.Packing.Cell $V (Omegyu.Std.Packing.representation $ty))
            Omegyu.Std.Packing.Cell.load), ref, ← `(none)⟩
      else
        let decode ← `(Omegyu.ofVal (α := $f.stx))
        let b ← `(Omegyu.Binding.leaf $ty $decode)
        columns := columns.push (m.index, indices[i]!, .shared b proj)
        members := members.set! m.index ⟨
          ← `(Omegyu.ReadAs $V $f.stx (Omegyu.Focus $V $ty) Omegyu.Focus.load), part,
          ← `(Omegyu.Components.inline $b)⟩
      let arg ← `(Omegyu.ofVal (α := $f.stx) $data)
      args := args.set! m.index arg
  let mut desc := descriptions.back?.getD (← `(Omegyu.StorageInfo.raw))
  for d in descriptions.pop.reverse do desc ← `(Omegyu.StorageInfo.pair $d $desc)
  if !single then desc ← `(Omegyu.StorageInfo.record $(quote info.name.getString!) $desc)
  let ofShape ← `(fun $x => $(apply (mkCIdent ctor.name) args))
  -- The columns were visited in physical order. The law compares the
  -- named projections in declaration order, including equal field types.
  let ordered := columns.qsort fun a b => a.1 < b.1
  let law ← liftMacroM (physicalLaw info shape n (ordered.map Prod.snd))
  if movable then
    cmds := cmds ++ (← liftMacroM (recordCommands info shape ofShape desc members))
    for chunk in chunks, i in [:chunks.size] do
      if chunk.direct then
        let m := chunk.members[0]!
        cmds := cmds.push (← liftMacroM (directLaw info shape m.field n indices[i]!))
    return cmds.push law
  let (at_, atOf) ← liftMacroM (container info shape)
  let mut projs := #[]
  for f in ctor.fields, a in members do
    projs := projs.push (← `(command|
      @[evm_simp] def $(info.within (`At ++ f.name)) {$V : Omegyu.Ty → Type}
          ($s : $(info.within `At) $V) : $a.handle := $a.store))
  let instances ← liftMacroM (storableInstances info shape atOf ofShape desc)
  return cmds ++ #[at_] ++ instances ++ projs ++ #[law]

private def Field.positionTerm (f : Field) (automatic : Bool) : MacroM Term :=
  match f.anchor with
  | none => if automatic then `(()) else `(Omegyu.Std.Packing.Generic.Anchor.auto)
  | some (true, p) => `(Omegyu.Std.Packing.Generic.Anchor.bit $p)
  | some (false, p) => `(Omegyu.Std.Packing.Generic.Anchor.slot $p)

/-- Emit just the typed source declaration. Its interpretations and
their proofs are shared by every derived record. -/
private def sourceCommand (info : Info) (automatic : Bool) :
    MacroM (Command × Term × Term) := do
  let source := info.within (`Groups ++ `source)
  let position ← if automatic then `(Omegyu.Std.Packing.Generic.Declaration.automatic)
    else `(id)
  let mut fields ← `(Omegyu.Std.Packing.Generic.Declaration.empty (position := $position))
  let mut projections ← `(fun _ : Omegyu.Shape => PUnit.{2})
  for f in info.ctors[0]!.fields do
    let name := quote f.name.getString!
    let pos ← f.positionTerm automatic
    fields ← `(Omegyu.Std.Packing.Generic.Declaration.field $fields $f.stx $name $pos)
    projections ← `(Omegyu.Std.Packing.Generic.More $projections $f.stx)
  let binders := (← info.explicits) ++ (← info.storables)
  let cmd ← `(command| def $source $binders* :
      Omegyu.Std.Packing.Generic.Declaration $position $projections := $fields)
  return (cmd, apply source info.args, projections)

private def capacityLaw (info : Info) (source shape proof : Term)
    (condition : Option (Ident × Term) := none) : MacroM Command := do
  let law := info.within (`Groups ++ `span_le)
  let mut binders := (← info.implicits) ++ (← info.storables)
  if let some (h, ok) := condition then
    binders := binders.push (← `(bracketedBinder| ($h : $ok)))
  `(command| theorem $law $binders* {n : Nat} :
      Omegyu.Std.Packing.Generic.Plan.Demand.Fits
        (Omegyu.Std.Packing.Generic.Declaration.demand $source) n →
      Omegyu.Shape.span $shape ≤ n := $proof)

/-- Compare the actual selected storage shape with the declaration.
The kernel computes the bound independently of proposed chunks. -/
def concreteCapacity (info : Info) : MacroM (Array Command) := do
  let (cmd, source, _) ← sourceCommand info false
  let shape ← `(Omegyu.Shape.of $(info.applied))
  let proof ← `(Omegyu.Std.Packing.Generic.Declaration.concrete_le
    $source $shape (by decide +kernel))
  return #[cmd, ← capacityLaw info source shape proof]

/-- An open record needs the field widths from the selected instances.
The same typed product selects the field for state and for code. -/
def genericCommands (info : Info) (values : Array Bool := #[]) : MacroM (Array Command) := do
  let ctor := info.ctors[0]!
  let opens ← info.storables
  let pinned := ctor.fields.any (·.anchor.isSome)
  let (cmd, source, projections) ← sourceCommand info (!pinned)
  let decl := info.within (`Groups ++ `record)
  let mut cmds := #[cmd]
  let mut r := apply decl info.args
  let mut condition := none
  let mut bound ← `(Omegyu.Std.Packing.Generic.Declaration.consecutive_le $source)
  if pinned then
    let raw := mkIdent `candidate
    let mut ps ← `(Omegyu.Std.Packing.Generic.Record.get $raw)
    let mut pins := #[]
    for f in ctor.fields.reverse do
      if let some (bit, base) := f.anchor then
        if let some label := f.namespaceLabel then
          let hash := info.within (`Namespaces ++ f.name)
          cmds := cmds.push (← `(command| theorem $hash :
            $base = Omegyu.Layout.namespaceSlot $label := by decide +kernel))
        let expected ← if bit then pure base else `($base * 256)
        let test ← `(Omegyu.Std.Packing.Generic.Field.offset (Prod.fst $ps) = $expected)
        pins := pins.push (f.name, test)
      ps ← `(Prod.snd $ps)
    let mut valid ← `(True)
    for (_, test) in pins.reverse do valid ← `($test ∧ $valid)
    let record ← `(Omegyu.Std.Packing.Generic.Record $projections)
    cmds := cmds.push (← `(command| def $decl $(← info.explicits)* $opens* :
        Option (Subtype (fun $raw : $record => $valid)) :=
      Omegyu.Std.Packing.Generic.Declaration.checked $source
        (fun $raw : $record => $valid)))
    let ok ← `(Option.isSome $r = true)
    let mut binders ← info.implicits
    binders := binders ++ opens
    let h ← if info.params.isEmpty then do
        let proofName := info.within (`Groups ++ `valid)
        cmds := cmds.push (← `(command| theorem $proofName : $ok := by decide +kernel))
        pure proofName
      else do
        let h := mkIdent `validLayout
        condition := some (h, ok)
        binders := binders.push (← `(bracketedBinder| ($h : $ok)))
        pure h
    bound ← `(Omegyu.Std.Packing.Generic.Declaration.checked_le $source $h)
    let checked ← `(Option.get $r $h)
    r ← `(Subtype.val $checked)
    let mut proof ← `(Subtype.property $checked)
    for (name, test) in pins do
      let thm := info.within (`Positions ++ name)
      cmds := cmds.push (← `(command| theorem $thm $binders* :
        (let $raw := $r; $test) := And.left $proof))
      proof ← `(And.right $proof)
  else
    cmds := cmds.push (← `(command| def $decl $(← info.explicits)* $opens* :
        Omegyu.Std.Packing.Generic.Record $projections :=
      Omegyu.Std.Packing.Generic.Builder.finish
        (Omegyu.Std.Packing.Generic.Declaration.consecutive $source)))
  let shape ← `(Omegyu.Std.Packing.Generic.Record.shape $r)
  cmds := cmds.push (← capacityLaw info source shape bound condition)
  let desc ← `(Omegyu.StorageInfo.record $(quote info.name.getString!)
    (Omegyu.Std.Packing.Generic.Record.info $r))
  let s := mkIdent `s
  let x := mkIdent `x
  let V := mkIdent `V
  let mut fields ← `(Omegyu.Std.Packing.Generic.Record.get $r)
  let mut args := #[]
  let mut members := #[]
  for f in ctor.fields.reverse, i in [:ctor.fields.size] do
    let p ← `(Prod.fst $fields)
    fields ← `(Prod.snd $fields)
    args := args.push (← `(Omegyu.Std.Packing.Generic.Field.read (α := $f.stx) $p $x))
    let handle ← `(Omegyu.Std.Packing.Generic.Field.Result $p $V)
    -- A closed, replaceable field keeps its source name whichever
    -- physical representation the traversal selects.
    let handle ← if values[ctor.fields.size - 1 - i]?.getD false then
        `(Omegyu.ReadAs $V $f.stx $handle (fun r => r.load))
      else pure handle
    members := members.push (⟨handle,
      ← `(Omegyu.Std.Packing.Generic.Field.store $p $s),
      ← `(Omegyu.Std.Packing.Generic.Field.components $p)⟩ : Accessor)
  let ofShape ← `(fun $x => $(apply (mkCIdent ctor.name) args.reverse))
  let view ← `(Omegyu.Std.Packing.Generic.Declaration.projection $source
    (Omegyu.Std.Packing.Generic.Record.get $r))
  let handle := apply (info.within `At) info.args
  let law ← projectionLaw info view handle condition
  return cmds ++ (← recordCommands info shape ofShape desc members.reverse condition) ++ #[law]

end Omegyu.Deriving
