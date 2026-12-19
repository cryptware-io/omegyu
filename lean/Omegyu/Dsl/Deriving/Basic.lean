import Lean.Elab.Deriving.Basic
import Lean.PrettyPrinter.Delaborator
import Omegyu.Attr
import Omegyu.Dsl.Box
import Omegyu.Lang.Events
import Omegyu.Std.Storage.Packing.Sequence
import Omegyu.Lang.Placement

/-!
# Deriving the language's view of Lean types

`deriving Storable`, `deriving Value`, `deriving Events` and
`deriving Errors` write, for a Lean structure or inductive, the instance
and the definitions an author would otherwise write by hand.  Each is
ordinary Lean that takes the instances of the types of the fields, so the
derives compose through instance search: a field may be of any type that
has an instance, a structure or an inductive deriving it among them, to
any depth.  A type with parameters takes one instance for each type of a
field that mentions them; for a field whose type does not, the instance is
looked for when the type derives, so a field that cannot be kept, passed
or emitted is an error there, which names it.

* `Storable` of a structure packs consecutive fields into checked groups.
  `AtSlot`, `AtNamespace` and `AtBit` pin relative offsets. Independent
  places retain their own shapes. The derive gives
  `S.At V`, the place of an `S` in code, with a function for each field
  giving the field's handle. Direct layouts get `S.as_f` lemmas for
  the independent places. Shared layouts use the field laws in
  `Std/Storage/Packing/Focus/Law.lean`. A closed record gets `Named S` for its
  root. An inductive with mutable payloads gives a sum with an
  alternative for each constructor, holding its fields as a structure
  does; `I.At V`; and `I.c.alt`, the alternative of each constructor `c`.
  A tag no alternative has reads as the first alternative as unwritten
  storage holds it. A replaceable sum overlays its alternatives.
* `Value` of a structure: a tuple of its fields, with their names for the
  ABI; `S.Expr V`, a value of it in code, with `S.Expr.mk`, a projection
  for each field and `withField` to replace one.  Of an inductive: a sum
  with an alternative for each constructor, its fields' tuple (one field is
  its type, none `unit`); `I.Expr V` with `I.Expr.c` for each constructor
  `c`, which takes the fields' expressions; `I.Arms V ι α`, a structure with
  a field for each constructor, named as it is, holding the code to run on
  its fields in a contract that installs `ι`; and `I.Expr.cases x arms`,
  which runs the arm of what `x` holds:
  `s.cases { pending := pure 0, filled := fun o t => … }`.  Lean completes
  the arms' names and names one missing.  When a type derives
  both, `Storable` keeps its own shape and `Value` passes it.
* `Events` and `Errors` of an inductive: for each constructor `c`, its
  declaration `E.c.decl`, named as the constructor, with the fields'
  types and names as its parameters (`Indexed α` for an indexed one), and
  its case `E.c.case`.  A constructor whose one field is of a type with
  `Events` (or `Errors`) adds that type's cases instead: a contract's
  events are its parts' events summed.  In code, `E.Expr V` has the
  constructors of `E` with expressions for fields, and `E.emit` emits one
  (`E.revert` reverts with one): `Event.emit (.Transfer a b x)`.

Each generated declaration has the declaration range and the documentation
of the author's declaration it stands for, a field or a constructor, so
that go-to-definition on `.Transfer` or `s.balances` lands on the author's
source.

Recursive positions compose through finite products and sums. A child
or a group of children contributes roots to the same checked arena.
One sort per distinct cyclic type application shares the arena. Indices,
proofs, dependent fields and empty inductives are refused. `Value` and `Storable`
instantiate universe parameters at level zero.
-/

namespace Omegyu.Deriving

open Lean Elab Command Meta Term

/-- One interpretation of a constructor field, shared by every pass. -/
inductive Position where
  | payload
  | nested (name : Name)
  deriving Inhabited, BEq

/-- A field of a constructor: its name (anonymous when it has none), its
type and the type as syntax; the index of the type among the types of
fields that mention a parameter; `C.Expr a…` when the type is `C a…` for a
`C` deriving `Value`; and the language's type of its values when that is a
constant, such as `Ty.address`. -/
structure Field where
  name : Name
  type : Lean.Expr
  stx : Term
  slot : Option Nat
  code : Option Term
  tau : Option Term
  position : Position := .payload
  anchor : Option (Bool × Term) := none
  namespaceLabel : Option Term := none
  deriving Inhabited

/-- A constructor and its fields. -/
structure Ctor where
  name : Name
  fields : Array Field
  owner : Nat := 0
  deriving Inhabited

/-- A vertex is one instantiated type at which recursion can restart.
Other constructors are interpreted inline, including those inside lists. -/
structure Vertex where
  name : Name
  type : Lean.Expr
  input : Term
  exported : Bool
  ctors : Array Ctor := #[]
  deriving Inhabited

inductive FragmentShape where
  | edge (target : Nat)
  | group (target : Nat) (array : Bool)
  | constructors (ctors : Array Ctor)
  | series (array : Bool) (item : Name)

structure Fragment where
  name : Name
  type : Lean.Expr
  input : Term
  shape : FragmentShape

/-- A type that derives: its name, its parameters with their types as
syntax, whether it is a structure, its constructors, and the types of
fields that mention a parameter, each once. -/
structure Info where
  name : Name
  params : Array (Ident × Term)
  isStruct : Bool
  ctors : Array Ctor
  opens : Array Term
  nested : Array Fragment := #[]
  vertices : Array Vertex := #[]

/-- An identifier that names a declaration whatever the namespace. -/
def global (n : Name) : Ident := mkIdent (`_root_ ++ n)

/-- A function applied to arguments, or alone when there are none. -/
def apply (f : Term) (args : Array Term) : Term := ⟨Syntax.mkApp f args⟩

/-- Binders. -/
abbrev Binders := Array (TSyntax ``Parser.Term.bracketedBinder)

/-- A name in the namespace of the type. -/
def Info.within (info : Info) (n : Name) : Ident := global (info.name ++ n)

/-- The parameters as arguments. -/
def Info.args (info : Info) : Array Term := info.params.map fun (x, _) => ⟨x.raw⟩

/-- The type applied to its parameters. -/
def Info.applied (info : Info) : Term := apply (mkCIdent info.name) info.args

/-- The parameters as implicit binders. -/
def Info.implicits (info : Info) : MacroM Binders :=
  info.params.mapM fun (x, t) => `(bracketedBinder| {$x : $t})

/-- The parameters as explicit binders. -/
def Info.explicits (info : Info) : MacroM Binders :=
  info.params.mapM fun (x, t) => `(bracketedBinder| ($x : $t))

/-- The `k`th identifier with a base name. -/
def nth (base : String) (k : Nat) : Ident := mkIdent (.mkSimple s!"{base}{k}")

/-- An expression as syntax, with full names. -/
def delab (e : Lean.Expr) : MetaM Term :=
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.proofs true)
    (PrettyPrinter.delab e)

/-- `C.Expr a…` for a type `C a…` whose `C` derives `Value`. -/
def codeOf (t : Lean.Expr) : MetaM (Option Term) := do
  let some c := t.getAppFn.constName? | return none
  let env ← getEnv
  unless env.contains (c ++ `Expr) && env.contains (c ++ `instValue) do return none
  let args ← t.getAppArgs.mapM fun a => delab a
  return some (apply (mkCIdent (c ++ `Expr)) args)

/-- The language's type of a closed type's values, when it is a constant. -/
def tyOf? (t : Lean.Expr) : MetaM (Option Term) := do
  let τ ← mkFreshExprMVar (some (mkConst ``Ty))
  if (← synthInstance? (mkApp2 (mkConst ``Value) t τ)).isNone then return none
  let τ ← instantiateMVars τ
  if τ.isConst then return some (← delab τ) else return none

/-- A record member's explicit position is relative to its parent.
Both open records and records with decomposable members use the
same typed position and the same unwrapped storage type. -/
def placement (name : Name) (t : Lean.Expr) :
    TermElabM (Lean.Expr × Option (Bool × Term) × Option Term) := do
  unless t.isAppOf ``AtBit || t.isAppOf ``AtSlot || t.isAppOf ``AtNamespace do
    return (t, none, none)
  let mut namespaceLabel := none
  let xs := t.getAppArgs
  let bit := t.isAppOf ``AtBit
  if !bit then
    unless ← isDefEq xs[2]! (mkConst ``Region.persistent) do
      throwError "{name} inherits its enclosing region. Choose transient storage at the root"
  let base ← delab xs[0]!
  let pos ← if t.isAppOf ``AtNamespace then do
      if xs[0]!.hasFVar then `(Omegyu.Layout.namespaceSlot $base)
      else
        let .lit (.strVal label) := (← whnf xs[0]!)
          | throwError "could not compute the namespace of {name}"
        namespaceLabel := some base
        pure (quote (Layout.namespaceSlot label))
    else pure base
  return (xs[1]!, some (bit, pos), namespaceLabel)

private structure Reading where
  opens : Array Lean.Expr := #[]
  stxs : Array Term := #[]
  nested : Array Fragment := #[]
  vertices : Array Vertex := #[]

private structure Graph where
  name : Name
  roots : List Name
  what : String

mutual

/-- Queue a cyclic type before following its fields. An edge can point
to an unfinished vertex. Inline descriptions are shared in postorder. -/
private partial def position (g : Graph) (c : Name) (shown : MessageData)
    (t : Lean.Expr) (s : Reading) : TermElabM (Position × Reading) := do
  let what := g.what
  let a ← whnf t
  if a.isForall then
    throwError "{what}: recursive field {shown} of `{c}` is a mapping. \
      A mapping has no enumerable keys for a finite traversal"
  if let some part := s.nested.find? (·.type == a) then
    return (.nested part.name, s)
  let stx ← delab t
  let add := fun (more : Reading) (shape : FragmentShape) =>
    let id := g.name ++ `Layers ++ Name.mkSimple s!"part{more.nested.size}"
    let part : Fragment := ⟨id, a, stx, shape⟩
    (Position.nested id, { more with nested := more.nested.push part })
  if let some i := s.vertices.findIdx? (·.type == a) then return add s (.edge i)
  if a.isAppOf ``List || a.isAppOf ``Array then
    let arr := a.isAppOf ``Array
    let (.nested item, more) ← position g c shown a.appArg! s | unreachable!
    if let some part := more.nested.find? (·.name == item) then
      if let .edge i := part.shape then return add more (.group i arr)
    return add more (.series arr item)
  let .const n us := a.getAppFn
    | throwError "{what}: recursive field {shown} of `{c}` needs a finite traversal"
  let family ← getConstInfoInduct n
  if g.roots.contains n || family.numIndices != 0 || family.ctors.isEmpty then
    throwError "{what}: recursive field {shown} of `{c}` needs a regular, non-indexed type at `{n}`"
  if family.isRec || family.all.length > 1 then
    let i := s.vertices.size
    let id := g.name ++ `Layers ++ Name.mkSimple s!"sort{i}"
    let vertex : Vertex := { name := id, type := a, input := stx, exported := false }
    return add { s with vertices := s.vertices.push vertex } (.edge i)
  let (cs, more) ← constructors g family us a.getAppArgs s
  return add more (.constructors cs)

/-- Traverse a finite type application once. Nested declarations are kept
as separate products and sums. Unfolding them into all combinations of
constructors would take exponential space. -/
private partial def constructors (g : Graph)
    (ind : InductiveVal) (levels : List Level) (args : Array Lean.Expr)
    (initial : Reading) : TermElabM (Array Ctor × Reading) := do
  let what := g.what
  let mut state := initial
  let mut ctors := #[]
  for c in ind.ctors do
    let ty ← instantiateForall ((← getConstInfoCtor c).instantiateTypeLevelParams levels) args
    let (fields, next) ← forallTelescope ty fun xs _ => do
      let mut s := state
      let mut fields := #[]
      for i in [:xs.size] do
        let x := xs[i]!
        let t ← inferType x
        let raw ← x.fvarId!.getUserName
        let name := if raw.hasMacroScopes then Name.anonymous else raw
        let shown := if raw.hasMacroScopes then m!"number {i + 1}" else m!"`{raw}`"
        if (← isProp t) then
          throwError "{what}: the field {shown} of `{c}` is a proof, which has no value to keep"
        if (xs.extract 0 i).any fun y => t.containsFVar y.fvarId! then
          throwError "{what}: the field {shown} of `{c}` depends on another field"
        unless (← whnf (← inferType t)) == mkSort Level.one do
          throwError "{what}: the field {shown} of `{c}` is of `{t}`, which is not a type of \
            values"
        let (t, anchor, namespaceLabel) ←
          if what == "deriving Storable" && ind.numParams > 0 && !ind.isRec &&
              isStructure (← getEnv) ind.name then placement name t
          else pure (t, none, none)
        let stx ← delab t
        let (pos, next) ← if (t.find? fun x => x.isConst && g.roots.contains x.constName!).isSome then do
          unless what == "deriving Value" || what == "deriving Storable" do
            throwError "{what}: recursive field {shown} of `{c}` needs a value representation"
          position g c shown t s
        else pure (.payload, s)
        s := next
        let code ← if pos == .payload then codeOf t else pure none
        let tau ← if pos != .payload || t.hasFVar || code.isSome then pure none else tyOf? t
        let mut slot := none
        if t.hasFVar && pos == .payload then
          -- Distinct names for the same type have the same Value output.
          let mut existing := none
          for previous in s.opens, k in [:s.opens.size] do
            if ← withReducible (isDefEq t previous) then
              existing := some k
              break
          match existing with
          | some k => slot := some k
          | none =>
            slot := some s.opens.size
            s := { s with opens := s.opens.push t, stxs := s.stxs.push stx }
        fields := fields.push { name, type := t, stx, slot, code, tau, position := pos, anchor, namespaceLabel }
      return (fields, s)
    state := next
    ctors := ctors.push { name := c, fields }
  return (ctors, state)

end

/-- Reads a type for a derive of `what`, refusing what has no finite shape.
With `levels`, a type with universe parameters is read at `Type`, as
`Option` is a value. -/
def read (declName : Name) (what : String) (levels := false) : TermElabM Info := do
  let ind ← getConstInfoInduct declName
  unless ind.levelParams.isEmpty || levels do
    throwError "{what}: `{declName}` has universe parameters; a type that derives it lives \
      in `Type`"
  let zeros := ind.levelParams.map fun _ => Level.zero
  unless ind.numIndices == 0 do
    throwError "{what}: `{declName}` has indices; only parameters are allowed"
  if ind.all.length > 1 && what != "deriving Value" && what != "deriving Storable" then
    throwError "{what}: a mutual declaration needs a value representation"
  let isStruct := isStructure (← getEnv) declName
  forallBoundedTelescope (ind.instantiateTypeLevelParams zeros) ind.numParams fun ps _ => do
    let params ← ps.mapM fun p => do
      let n ← p.fvarId!.getUserName
      if n.hasMacroScopes then throwError "{what}: name the parameters of `{declName}`"
      return (mkIdent n, ← delab (← inferType p))
    let vertices ← ind.all.toArray.mapM fun name => do
      let type := mkAppN (mkConst name zeros) ps
      return ({ name, type, input := ← delab type, exported := true } : Vertex)
    let g : Graph := ⟨ind.all.headD declName, ind.all, what⟩
    let mut state : Reading := { vertices }
    let mut i := 0
    while i < state.vertices.size do
      let v := state.vertices[i]!
      let .const n us := v.type.getAppFn | unreachable!
      let entry ← getConstInfoInduct n
      unless entry.numIndices == 0 do
        throwError "{what}: `{n}` has indices; only parameters are allowed"
      let (ctors, more) ← constructors g entry us v.type.getAppArgs state
      let owned := ctors.map fun c => { c with owner := i }
      state := { more with vertices := more.vertices.set! i { v with ctors := owned } }
      i := i + 1
    return {
      name := g.name, params, isStruct, ctors := state.vertices.flatMap (·.ctors)
      opens := state.stxs, nested := state.nested, vertices := state.vertices }

/-- Whether a type mentions no parameter of the type that derives. -/
def closed (e : Lean.Expr) : Bool := !e.hasFVar

/-- Fails with a message naming the field unless instance search finds an
instance of the class at the field's type, with fresh output parameters.
A type that mentions a parameter is checked where the type is used. -/
def ensure (what : String) (ctor : Name) (f : Field) (cls : Name) (outs : List Lean.Expr)
    (why : MessageData) : TermElabM Unit := do
  unless closed f.type do return
  let outs ← outs.mapM fun t => mkFreshExprMVar (some t)
  let goal := mkAppN (mkConst cls) (#[f.type] ++ outs.toArray)
  if (← synthInstance? goal).isNone then
    throwError "{what}: the field `{f.name}` of `{ctor}` is of `{f.type}`, {why}"

/-- A generated declaration and the author's declaration it stands for, with
documentation of its own when the author's would not describe it. -/
structure Link where
  generated : Name
  source : Name
  doc : Option String := none

/-- A link, with documentation of its own when given. -/
def link (generated source : Name) (doc : Option String := none) : Link :=
  { generated, source, doc }

/-- The documentation of a declaration.  A constructor's is stored only
after the handlers of its type's `deriving` clause run, so for one of this
file it is read from the source: its range starts at its doc comment. -/
def docOf? (source : Name) : CommandElabM (Option String) := do
  if let some doc ← findDocString? (← getEnv) source then return some doc
  unless (← getEnv).getModuleIdxFor? source |>.isNone do return none
  let some r ← findDeclarationRanges? source | return none
  let map ← getFileMap
  let text := String.Pos.Raw.extract map.source (map.ofPosition r.range.pos)
    (map.ofPosition r.selectionRange.pos)
  let text := text.trimAscii.toString
  unless text.startsWith "/--" do return none
  match (text.drop 3).toString.splitOn "-/" with
  | doc :: _ :: _ => return some doc.trimAscii.toString
  | _ => return none

/-- Elaborates generated commands, each generated declaration at the range
of the author's declaration it stands for, so that go-to-definition lands
there, and with that declaration's documentation or its own.  A range is
kept once set, so it is set before the declaration is elaborated. -/
def elabLinked (links : Array Link) (cmds : Array Command) : CommandElabM Unit := do
  for l in links do
    if let some r ← findDeclarationRanges? l.source then addDeclarationRanges l.generated r
  for cmd in cmds do elabCommand cmd
  for l in links do
    let doc ← match l.doc with
      | some d => pure (some d)
      | none => docOf? l.source
    if let some d := doc then addDocStringCore l.generated d

/-! ## Products and their paths -/

/-- Shapes side by side: one alone, none the empty tuple's. -/
def product : List Term → MacroM Term
  | [] => `(Omegyu.Shape.value Omegyu.Ty.unit)
  | [s] => pure s
  | s :: rest => do `(Omegyu.Shape.prod $s $(← product rest))

/-- What a projection takes of a nested pair: `first` for the component at
`i` of `n`, `second` for the rest. -/
def component (first second : Term → MacroM Term) (x : Term) (n i : Nat) : MacroM Term := do
  let mut t := x
  for _ in [0:i] do t ← second t
  if i + 1 < n then first t else pure t

/-- The component at `i` of `n` of a value of a product of shapes. -/
def pairAt (x : Term) (n i : Nat) : MacroM Term :=
  component (fun t => `(Prod.fst $t)) (fun t => `(Prod.snd $t)) x n i

/-- The place of the component at `i` of `n` of a product of shapes. -/
def placeAt (x : Term) (n i : Nat) : MacroM Term :=
  component (fun t => `(Omegyu.Ref.fst $t)) (fun t => `(Omegyu.Ref.snd $t)) x n i

/-- The value at `i` of some values, which end with `()`. -/
def valueAt (x : Term) (i : Nat) : MacroM Term := do
  let mut t := x
  for _ in [0:i] do t ← `(Prod.snd $t)
  `(Prod.fst $t)

/-- A member of a tuple at an index. -/
def member : Nat → MacroM Term
  | 0 => `(Omegyu.Member.here)
  | i + 1 => do `(Omegyu.Member.there $(← member i))

/-- An alternative of a sum at an index. -/
def alternative : Nat → MacroM Term
  | 0 => `(Omegyu.Shape.Alt.here)
  | i + 1 => do `(Omegyu.Shape.Alt.there $(← alternative i))

/-! ## Storage -/

/-- The type of `(V : Ty → Type) → Type`. -/
def storeType : Lean.Expr :=
  mkForall `V .default (mkForall `τ .default (mkConst ``Ty) (mkSort Level.one)) (mkSort Level.one)

/-- Checks a field of a type kept in storage. -/
def storableField (c : Name) (f : Field) : TermElabM Unit := do
  let what := "deriving Storable"
  if f.type.isForall && closed f.type.bindingDomain! then
    let κ := f.type.bindingDomain!
    let goal := mkApp2 (mkConst ``Value) κ (← mkFreshExprMVar (some (mkConst ``Ty)))
    if (← synthInstance? goal).isNone then
      throwError "{what}: the field `{f.name}` of `{c}` is a mapping whose key `{κ}` is no \
        value of the language: a key is a value, never a mapping"
  ensure what c f ``Storable [mkConst ``Shape, storeType]
    m!"which has no `Storable` instance: a field holds a value of the language, a function \
      to a storable type, a list, a pair, or a structure or inductive deriving `Storable`"

/-- The shape of a field: that of its type, or that its type's instance
takes when the type mentions a parameter. -/
def Field.shape (f : Field) : MacroM Term :=
  match f.slot with
  | some k => `($(nth "σ" k))
  | none => `((Omegyu.Shape.of $f.stx))

/-- The instances of the types of fields that mention a parameter. -/
def Info.storables (info : Info) : MacroM Binders := do
  let mut bs := #[]
  for k in [0:info.opens.size] do
    bs := bs.push (← `(bracketedBinder| {$(nth "σ" k) : Omegyu.Shape}))
    bs := bs.push (← `(bracketedBinder| {$(nth "S" k) : (Omegyu.Ty → Type) → Type}))
    bs := bs.push (← `(bracketedBinder| [Omegyu.Storable $(info.opens[k]!) $(nth "σ" k)
      $(nth "S" k)]))
  return bs

/-- `T.At`, and the type of the place of a `T` in code but for `V`. -/
def container (info : Info) (shape : Term) : MacroM (Command × Term) := do
  let at_ := info.within `At
  if info.params.isEmpty then
    return (← `(command| def $at_ (V : Omegyu.Ty → Type) : Type := Omegyu.Ref V $shape), at_)
  return (← `(command| def $at_ $(← info.explicits)* (σ : Omegyu.Shape) (V : Omegyu.Ty → Type) :
      Type := Omegyu.Ref V σ), apply at_ (info.args.push shape))

/-- Each open field contributes one plan. The body receives a resolved
instance for each argument only when they all succeeded. -/
def storagePlan (info : Info) (body : Term) (extra : Binders := #[]) : MacroM Command := do
  let mut binders := #[]
  let mut result := body
  for t in info.opens, k in [:info.opens.size] do
    binders := binders.push (← `(bracketedBinder| [$(nth "plan" k) : Omegyu.StoragePlan $t]))
  for k in (Array.range info.opens.size).reverse do
    let σ := nth "σ" k
    let S := nth "S" k
    result ← `(Omegyu.StoragePlan.bind $(nth "plan" k)
      fun {$σ $S} [Omegyu.Storable $(info.opens[k]!) $σ $S] => $result)
  `(command| @[evm_simp] instance $(info.within `instStorable):ident
      $(← info.implicits)* $binders* $extra* : Omegyu.StoragePlan $(info.applied) := $result)

/-- A constructor with several fields has the same layout problem as
a record. An annotation also needs a record base, even on a lone field. -/
def Field.placed (f : Field) : Bool :=
  f.type.isAppOf ``AtSlot || f.type.isAppOf ``AtNamespace || f.type.isAppOf ``AtBit

/-- Replacement depends on the ownership of each field, independently
of how many words its concrete layout saves. -/
private def replaceable (types : Array Term) : MacroM Term := do
  let mut ok ← `(true)
  for t in types.reverse do ok ← `(Omegyu.Storable.replaceable $t && $ok)
  return ok

/-- The instance of `Storable` and of `Named`. -/
def storableInstances (info : Info) (shape atOf ofShape description : Term)
    (binding? : Option (Term × Term) := none) (overlay : Bool := false)
    (pinned : Bool := false) : MacroM (Array Command) := do
  let (store, components) ← match binding? with
    | some terms => pure terms
    | none => pure (← `(fun r => r), ← `(none))
  let owned ← if info.isStruct && !pinned && !info.ctors[0]!.fields.any Field.placed then
      replaceable (info.ctors[0]!.fields.map (·.stx))
    else `(false)
  let data ← `(({ ofShape := $ofShape, info := $description, store := $store,
                  components := $components, replaceable := $owned } :
                  Omegyu.StorageData $(info.applied) $shape $atOf))
  let mut cmds := #[]
  if info.opens.isEmpty then
    cmds := cmds.push (← `(command| @[evm_simp] instance $(info.within `instStorable):ident
      $(← info.implicits)* : Omegyu.Storable $(info.applied) $shape $atOf := ⟨$data⟩))
  else
    if overlay then
      let movable ← replaceable info.opens
      let evidence ← `(bracketedBinder| [Omegyu.Std.Packing.Cell.Replacement $(info.applied)])
      cmds := cmds.push (← storagePlan info
        (← `(Omegyu.Std.Packing.Cell.choose $movable $data)) #[evidence])
    else
      cmds := cmds.push (← storagePlan info (← `(Omegyu.StoragePlan.accept $data)))
  if info.params.isEmpty then
    cmds := cmds.push (← `(command|
      @[evm_simp] instance $(info.within `instNamed):ident : Omegyu.Named $(info.applied) :=
        ⟨$(quote (toString info.name))⟩))
  return cmds

/-- The documentation of the `simp` lemma of a field. -/
def asDoc (T f : Name) : String :=
  s!"A state holds in the field `{f}` of a `{T}` what the field's place holds."

/-- A record's physical components can occur in a different order from
its constructor arguments. Use the same projections for code and values. -/
structure RecordOrder where
  shape : Term
  indices : Array Nat
  count : Nat

def inOrder (ctor : Ctor) : MacroM RecordOrder := do
  return ⟨← product (← ctor.fields.mapM (·.shape)).toList,
    Array.range ctor.fields.size, ctor.fields.size⟩

private def fieldInfo (fields : Array Field) (indices : Array Nat) (count : Nat) :
    MacroM Term := do
  -- A relative layout also has gaps and a trailing unit. They carry no labels.
  let raw ← `(Omegyu.StorageInfo.raw)
  let mut parts := Array.replicate count raw
  for f in fields, i in indices, j in [:fields.size] do
    let label := match f.name with
      | .str _ name => name
      | _ => s!"x{j}"
    let part ← `(Omegyu.StorageInfo.field $(quote label) (Omegyu.StorageInfo.of $f.stx))
    parts := parts.set! i part
  let mut tree := parts.back?.getD raw
  for part in parts.pop.reverse do tree ← `(Omegyu.StorageInfo.pair $part $tree)
  return tree

/-- Relate a field which occupies a complete subtree to its physical place. -/
def directLaw (info : Info) (shape : Term) (f : Field) (n i : Nat) : MacroM Command := do
  let implicits ← info.implicits
  let opens ← info.storables
  let st := mkIdent `st
  let p := mkIdent `p
  let field := mkIdent (`_root_ ++ info.name ++ f.name)
  let fieldPlace ← component (fun t => `(Omegyu.Place.fst $t))
    (fun t => `(Omegyu.Place.snd $t)) p n i
  -- Elaborated in place, so that the documentation is added to the theorem.
  `(command|
    set_option Elab.async false in
    @[simp] theorem $(info.within (.mkSimple s!"as_{f.name}")) $implicits* $opens*
        ($st : Omegyu.State)
        ($p : Omegyu.Place $shape) :
        $field (Omegyu.State.as $st $(info.applied) $p)
          = Omegyu.State.as $st $f.stx $fieldPlace := rfl)

/-- The commands `deriving Storable` writes for a structure. -/
def storableStruct (info : Info) (order : RecordOrder) (pinned := false) :
    MacroM (Array Command) := do
  let ctor := info.ctors[0]!
  let n := order.count
  let shape := order.shape
  let (at_, atOf) ← container info shape
  let x := mkIdent `x
  let mut args := #[]
  for f in ctor.fields, i in order.indices do
    args := args.push (← `(Omegyu.Storable.ofShape (α := $f.stx) $(← pairAt x n i)))
  let ofShape ← `(fun $x => $(apply (mkCIdent ctor.name) args))
  let fields ← fieldInfo ctor.fields order.indices n
  let description ← `(Omegyu.StorageInfo.record $(quote info.name.getString!) $fields)
  let mut cmds := #[at_] ++ (← storableInstances info shape atOf ofShape description (pinned := pinned))
  let implicits ← info.implicits
  let opens ← info.storables
  let s := mkIdent `s
  let V := mkIdent `V
  for f in ctor.fields, i in order.indices do
    cmds := cmds.push (← `(command|
      @[evm_simp] def $(info.within (`At ++ f.name)) $implicits* $opens*
          {$V : Omegyu.Ty → Type} ($s : $(apply atOf #[V])) : Omegyu.Store $V $f.stx :=
        Omegyu.Storable.store $f.stx $(← placeAt s n i)))
    cmds := cmds.push (← directLaw info shape f n i)
  return cmds

def Ctor.grouped (c : Ctor) : Bool :=
  c.fields.size > 1 || c.fields.any Field.placed

private structure Payload where
  type : Term
  argument : Term → MacroM Term
  info : Term
  declaration : Option Command := none
  deriving Inhabited

/-- Empty and unary products use their unit and identity directly.
Every other product goes through the normal record derive. -/
private def payload (info : Info) (c : Ctor) : MacroM Payload := do
  if c.fields.isEmpty then
    return ⟨← `(Unit), fun _ => pure (mkCIdent c.name), ← `(Omegyu.StorageInfo.raw), none⟩
  let label := quote c.name.getString!
  unless c.grouped do
    let f := c.fields[0]!
    let fields ← fieldInfo c.fields #[0] 1
    return ⟨f.stx, fun x => pure (apply (mkCIdent c.name) #[x]),
      ← `(Omegyu.StorageInfo.record $label $fields), none⟩
  let name := c.name ++ `Payload
  let mut fields : Array (TSyntax ``Parser.Command.structExplicitBinder) := #[]
  let mut projections := #[]
  for f in c.fields, i in [:c.fields.size] do
    let key := if f.name.isAnonymous then nth "x" i else mkIdent f.name
    fields := fields.push (← `(Parser.Command.structExplicitBinder| ($key : $f.stx)))
    projections := projections.push (mkCIdent (name ++ key.getId))
  let decl ← `(command|
    structure $(global name) $(← info.explicits)* where
      $[$fields:structExplicitBinder]*
      deriving Omegyu.Storable)
  let ty := apply (mkCIdent name) info.args
  let build : Term → MacroM Term := fun x => pure (apply (mkCIdent c.name) (projections.map fun p => apply p #[x]))
  return ⟨ty, build, ← `(Omegyu.StorageInfo.of $ty), some decl⟩

private def Payload.build (p : Payload) (x : Term) : MacroM Term := do
  let v := mkIdent `fields
  `(let $v := Omegyu.Storable.ofShape (α := $p.type) $x
    $(← p.argument v))

/-- The commands `deriving Storable` writes for an inductive. -/
def storableSum (info : Info) (overlay := false) : MacroM (Array Command) := do
  let parts ← info.ctors.mapM (payload info)
  -- Bind the selected plan for each open product, including the proof
  -- of any relative placements. Repeated fields share their plan.
  let mut types := #[]
  for c in info.ctors, p in parts do
    if c.fields.any (·.slot.isSome) && !types.contains p.type then
      types := types.push p.type
  let info := { info with opens := types }
  let alts ← parts.mapM fun p => `(Omegyu.Shape.of $p.type)
  let list ← `([$alts,*])
  let shape ← `(Omegyu.Shape.sum $list)
  let (at_, atOf) ← container info shape
  let x := mkIdent `x
  let mut arms : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for j in [0:info.ctors.size] do
    let mut pat ← `(Sum.inl $x)
    for _ in [0:j] do pat ← `(Sum.inr $pat)
    arms := arms.push (← `(Parser.Term.matchAltExpr| | some $pat => $(← parts[j]!.build x)))
  let e := mkIdent `e
  let mut last ← `(Sum.inr $e)
  for _ in [1:info.ctors.size] do last ← `(Sum.inr $last)
  arms := arms.push (← `(Parser.Term.matchAltExpr| | some $last => nomatch $e))
  let blank ← `((Omegyu.Shape.blank $(alts[0]!)))
  arms := arms.push (← `(Parser.Term.matchAltExpr| | none => $(← parts[0]!.build blank)))
  let o := mkIdent `o
  let ofShape ← `(fun $o => match $o:ident with $arms:matchAlt*)
  let mut casesInfo ← `(Omegyu.StorageInfo.raw)
  for c in info.ctors.reverse, p in parts.reverse do
    let label := quote c.name.getString!
    casesInfo ← `(Omegyu.StorageInfo.alt (.field $label $p.info) $casesInfo)
  let description ← `(Omegyu.StorageInfo.record $(quote info.name.getString!) $casesInfo)
  let mut cmds := parts.filterMap (·.declaration) ++ #[at_] ++
    (← storableInstances info shape atOf ofShape description (overlay := overlay))
  let implicits ← info.implicits
  let opens ← info.storables
  for j in [0:info.ctors.size] do
    cmds := cmds.push (← `(command|
      def $(global (info.ctors[j]!.name ++ `alt)) $implicits* $opens* :
          Omegyu.Shape.Alt $list $(alts[j]!) := $(← alternative j)))
  return cmds

/-- What `deriving Storable` writes, at the author's declarations. -/
def storableLinks (info : Info) : Array Link := Id.run do
  let T := info.name
  let mut links := #[link (T ++ `At) T s!"The place of a `{T}` in code.",
    link (T ++ `instStorable) T]
  if info.params.isEmpty then links := links.push (link (T ++ `instNamed) T)
  for c in info.ctors do
    if info.isStruct then
      for f in c.fields do
        links := links.push (link (T ++ `At ++ f.name) (T ++ f.name))
        links := links.push (link (T ++ .mkSimple s!"as_{f.name}") (T ++ f.name)
          (asDoc T f.name))
    else
      links := links.push (link (c.name ++ `alt) c.name
        s!"The alternative of `{c.name}` in the shape of `{T}`.")
  return links

/-- The span of the actual instance selected for a field. -/
def fieldSpan (f : Field) : TermElabM Nat := do
  let shape ← mkFreshExprMVar (mkConst ``Shape)
  let store ← mkFreshExprMVar storeType
  let _ ← synthInstance (mkApp3 (mkConst ``Storable) f.type shape store)
  let span := mkApp (mkConst ``Shape.span) (← instantiateMVars shape)
  let some width ← getNatValue? (← whnf span)
    | throwError "could not compute the slot count of {f.name}"
  return width

end Omegyu.Deriving
