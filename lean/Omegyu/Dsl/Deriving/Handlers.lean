import Omegyu.Dsl.Deriving.Recursive
import Omegyu.Dsl.Packing.Record

/-!
# Deriving values, storage, events and errors

[Basic](Basic.lean) reads the type graph. [Value](Value.lean)
emits typed operations on products and sums. [Recursive](Recursive.lean)
interprets every layer of a recursive family using those operations.
A record gets storage groups for fields that share words.
Whole values can overlay alternative payloads. A mapping, growable list
or separately addressable record needs its own location.
-/

namespace Omegyu.Deriving

open Lean Elab Command Meta Term

/-- `deriving Value`. -/
def valueHandler (declNames : Array Name) : CommandElabM Bool := do
  for declName in declNames do
    -- A replaceable inductive can derive its value instance through Storable first.
    if (← getEnv).contains (declName ++ `instValue) &&
        (← getEnv).contains (declName ++ `instStorable) then continue
    let info ← liftTermElabM <| read declName "deriving Value" (levels := true)
    if info.boxed then
      deriveBox info
      continue
    let cmds ← liftTermElabM do
      if !info.isStruct then
        if info.ctors.isEmpty then
          throwError "deriving Value: `{declName}` has no constructor, so no value"
        for c in info.ctors do
          for f in c.fields do
            ensure "deriving Value" c.name f ``Value [mkConst ``Ty]
              m!"which is no value of the language: a field is a value, a list or array of \
                values, or a type deriving `Value`; a mapping is never a value"
        liftMacroM (valueSum info)
      else
        let ctor := info.ctors[0]!
        for f in ctor.fields do
          ensure "deriving Value" ctor.name f ``Value [mkConst ``Ty]
            m!"which is no value of the language: a member is a value, a list or array of \
              values, or a structure deriving `Value`; a mapping is never a value"
        liftMacroM (valueStruct info)
    elabLinked (if info.isStruct then valueLinks info else sumLinks info) cmds
  return true

/-- A value with no independent mutable members, such as an inductive,
is stored and replaced through its public value type. -/
def packedValue (info : Info) : MacroM (Array Command) := do
  let α := info.applied
  let τ ← `(Omegyu.Ty.of $α)
  let fmt ← `(Omegyu.Std.Packing.representation $τ)
  let access ← `(Omegyu.Std.Packing.Schema.access $fmt)
  let shape ← `(Omegyu.Std.Packing.Access.storage $access)
  let mut cmds := #[← `(command|
    @[evm_simp] instance $(info.within `instStorable):ident
        $(← info.implicits)* $(← info.values)* :
        Omegyu.Storable $α $shape (fun V => Omegyu.Std.Packing.Cell V $fmt) :=
      ⟨Omegyu.Std.Packing.Whole.data (Omegyu.Std.Packing.Whole.packed $τ) (Omegyu.ofVal (α := $α))⟩)]
  if info.params.isEmpty then
    cmds := cmds.push (← `(command| instance $(info.within `instNamed):ident :
      Omegyu.Named $α := ⟨$(quote (toString info.name))⟩))
  return cmds

/-- A sum of replaceable payloads is one value. An alternative with
its own mutable storage must remain reachable across tag changes. -/
private def whole (info : Info) : TermElabM Bool := do
  if info.isStruct then return false
  for c in info.ctors do
    for f in c.fields do
      if f.placed then return false
      if closed f.type then
        let τ ← mkFreshExprMVar (some (mkConst ``Ty))
        if (← synthInstance? (mkApp2 (mkConst ``Value) f.type τ)).isNone then return false
        let movable ← mkAppOptM ``Storable.replaceable #[some f.type, none, none, none]
        unless (← whnf movable).isConstOf ``Bool.true do return false
  return true

/-- `deriving Storable`. -/
def storableHandler (declNames : Array Name) : CommandElabM Bool := do
  for declName in declNames do
    let info ← liftTermElabM (read declName "deriving Storable" (levels := true))
    if info.ctors.isEmpty then
      throwError "deriving Storable: `{declName}` has no constructor, so no value to keep"
    if info.boxed then
      deriveBox info
    else if ← liftTermElabM (whole info) then
      unless (← getEnv).contains (declName ++ `instValue) do
        discard <| valueHandler #[declName]
      if info.opens.isEmpty then
        elabLinked #[link (declName ++ `instStorable) declName] (← liftMacroM (packedValue info))
      else
        let cmds ← liftMacroM (storableSum info true)
        elabLinked (storableLinks info) cmds
    else
      let (links, cmds) ← liftTermElabM do
        let links := storableLinks info
        let packedLinks := fun (fields : Array Field) => fields.map fun f =>
          link (info.name ++ `At ++ f.name) (info.name ++ f.name)
        if info.isStruct && (info.params.isEmpty || info.ctors[0]!.fields.isEmpty) then
          let chunks ← PackedRecord.plan info
          let fields := info.ctors[0]!.fields
          let source ← PackedRecord.declaration info
          if ← PackedRecord.expands chunks then
            let values ← source.ctors[0]!.fields.mapM fun f =>
              return (← PackedRecord.valueType? f.type).isSome
            return (packedLinks fields, ← liftMacroM (genericCommands source values))
          let capacity ← liftMacroM (concreteCapacity source)
          if PackedRecord.relocatable chunks ||
              chunks.any (fun c => !c.direct || c.members[0]!.field.type.isAppOf ``Compact) then
            return (packedLinks fields, (← packedCommands info chunks) ++ capacity)
          if fields.any (fun f => f.type.isAppOf ``AtSlot || f.type.isAppOf ``AtNamespace) then
            return (links, (← relative info chunks) ++ capacity)
          let order ← liftMacroM (inOrder info.ctors[0]!)
          return (links, (← liftMacroM (independentCommands info order)) ++ capacity)
        for c in info.ctors do
          unless !info.isStruct && c.grouped do
            for f in c.fields do storableField c.name f
        if info.isStruct then
          return (packedLinks info.ctors[0]!.fields, ← liftMacroM (genericCommands info))
        return (links, ← liftMacroM (storableSum info))
      elabLinked links cmds
  return true

/-! ## Events and errors -/

/-- The field of a constructor that holds another type's events or errors:
its one field, when its type has an instance of the class. -/
def composite? (cls : Name) (c : Ctor) : TermElabM (Option Field) := do
  let #[f] := c.fields | return none
  if !closed f.type then return none
  if (← synthInstance? (mkApp (mkConst cls) f.type)).isSome then return some f
  return none

/-- The declaration and the case of a constructor. -/
def declaration (events : Bool) (T : Ident) (c : Ctor) : MacroM (Array Command) := do
  let decl := global (c.name ++ `decl)
  let case := global (c.name ++ `case)
  let label := quote (toString c.name.getString!)
  let names : Array Term := c.fields.map fun f =>
    quote (if f.name.isAnonymous then "" else toString f.name)
  let params ← c.fields.mapM (·.ty)
  let flags : Array Term := c.fields.map fun f =>
    if f.type.isAppOfArity ``Indexed 1 then mkIdent ``true else mkIdent ``false
  let x := mkIdent `x
  let args ← (Array.range c.fields.size).mapM fun i => do `(Omegyu.ofVal $(← valueAt x i))
  let build ← if c.fields.isEmpty then `(fun _ => $(mkCIdent c.name))
    else `(fun $x => $(apply (mkCIdent c.name) args))
  if events then
    return #[
      ← `(command| @[reducible] def $decl : Omegyu.EventDecl :=
            { name := $label, params := [$params,*], indexed := [$flags,*],
              names := [$names,*] }),
      ← `(command| def $case : Omegyu.EventCase $T := ⟨$decl, $build⟩)]
  return #[
    ← `(command| @[reducible] def $decl : Omegyu.ErrorDecl :=
          { name := $label, params := [$params,*], names := [$names,*] }),
    ← `(command| def $case : Omegyu.ErrorCase $T := ⟨$decl, $build⟩)]

/-- What code does with an event or an error: emit it or revert with it. -/
def operation (events : Bool) : Name := if events then `emit else `revert

/-- `E.Expr`, whose constructors are those of `E` with the values of their
fields in code, and `E.emit` (`E.revert` for errors), which emits one (or
reverts with one).  A constructor that holds another type's events holds
them in code, and emits them as that type does. -/
def mirror (events : Bool) (info : Info) (subs : Array (Option Name)) :
    MacroM (Array Command) := do
  let V := mkIdent `V
  let ty := info.within `Expr
  let mut ctors : Array (TSyntax ``Parser.Command.ctor) := #[]
  let mut arms : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for (c, sub) in info.ctors.zip subs do
    let short := Name.mkSimple c.name.getString!
    let pat := mkCIdent (info.name ++ `Expr ++ short)
    let xs := (Array.range c.fields.size).map (nth "x")
    let binders ← (c.fields.zip xs).mapM fun (f, x) => do
      let name := if f.name.isAnonymous then x else mkIdent f.name
      let type ← match sub with
        | some s => pure (apply (mkCIdent (s ++ `Expr)) #[V])
        | none => f.codeType V
      `(bracketedBinder| ($name : $type))
    ctors := ctors.push
      (← `(Parser.Command.ctor| | $(mkIdent short):ident $binders:bracketedBinder*))
    let body ← match sub with
      | some s => pure (apply (mkCIdent (s ++ operation events)) xs.toList.toArray)
      | none => do
        let args ← xs.foldrM (fun x rest => `(($x, $rest))) (← `(()))
        let decl := global (c.name ++ `decl)
        if events then `(Omegyu.emitEvent $decl $args) else `(Omegyu.revertWith $decl $args)
    arms := arms.push (← `(Parser.Term.matchAltExpr| | $(apply pat xs) => $body))
  let e := mkIdent `e
  let cases ← if arms.isEmpty then `(nomatch $e) else `(match $e:ident with $arms:matchAlt*)
  let op := info.within (operation events)
  let def_ ← if events then
      `(command| @[evm_simp] def $op {$V : Omegyu.Ty → Type} {ι : Omegyu.Operand} :
          $ty $V → Omegyu.Code $V ι Unit := fun $e => $cases)
    else
      `(command| @[evm_simp] def $op {$V : Omegyu.Ty → Type} {ι : Omegyu.Operand} {α : Type} :
          $ty $V → Omegyu.Code $V ι α := fun $e => $cases)
  return #[← `(command| inductive $ty ($V : Omegyu.Ty → Type) : Type where $ctors:ctor*), def_]

/-- What `deriving Events` or `deriving Errors` writes, at the author's
declarations. -/
def eventLinks (events : Bool) (info : Info) (subs : Array (Option Name)) : Array Link := Id.run do
  let T := info.name
  let (kind, op) := if events then ("event", "Emits") else ("error", "Reverts with")
  let mut links := #[link (T ++ (if events then `instEvents else `instErrors)) T,
    link (T ++ `Expr) T s!"An {kind} of `{T}` in code: its fields are expressions.",
    link (T ++ operation events) T s!"{op} an {kind} of `{T}`."]
  for (c, sub) in info.ctors.zip subs do
    links := links.push (link (T ++ `Expr ++ .mkSimple c.name.getString!) c.name)
    if sub.isNone then
      links := links.push (link (c.name ++ `decl) c.name
        s!"The ABI declaration of `{c.name}`.")
      links := links.push (link (c.name ++ `case) c.name
        s!"`{c.name}`'s declaration and how to read it back.")
  return links

/-- The commands `deriving Events` or `deriving Errors` writes, and the
author's declarations they stand for. -/
def declarations (events : Bool) (declName : Name) :
    TermElabM (Array Command × Array Link) := do
  let what := if events then "deriving Events" else "deriving Errors"
  let info ← read declName what
  unless info.params.isEmpty do
    throwError "{what}: `{declName}` has parameters; an event or error type has none"
  if info.isStruct then
    throwError "{what}: `{declName}` is a structure; an {if events then "event" else "error"} \
      type is an inductive whose constructors are its {if events then "events" else "errors"}"
  let cls := if events then ``Events else ``Errors
  let T := mkCIdent declName
  let mut cmds := #[]
  let mut parts : Array Term := #[]
  let mut subs : Array (Option Name) := #[]
  for c in info.ctors do
    let ctorId := mkCIdent c.name
    if let some f ← composite? cls c then
      let some sub := f.type.constName? | throwError "{what}: `{f.type}` is no type name"
      unless (← getEnv).contains (sub ++ `Expr) && (← getEnv).contains (sub ++ operation events) do
        throwError "{what}: the field `{f.name}` of `{c.name}` holds `{sub}`, whose \
          {if events then "events" else "errors"} have no form in code; derive them with \
          `{what}`"
      subs := subs.push (some sub)
      parts := parts.push (← liftMacroM <|
        if events then `((Omegyu.Events.cases (E := $f.stx)).map (Omegyu.EventCase.map $ctorId))
        else `((Omegyu.Errors.cases (E := $f.stx)).map (Omegyu.ErrorCase.map $ctorId)))
      continue
    subs := subs.push none
    for f in c.fields do
      if f.type.isAppOfArity ``Indexed 1 && !events then
        throwError "{what}: the field `{f.name}` of `{c.name}` is indexed; only an event's \
          parameters are"
      ensure what c.name f ``Value [mkConst ``Ty]
        m!"which is no value of the language, so it cannot be a parameter: a mapping, a \
          list kept in storage or a structure without `Value` is none"
    cmds := cmds ++ (← liftMacroM (declaration events T c))
    parts := parts.push (← liftMacroM `([$(global (c.name ++ `case))]))
  let all ← liftMacroM <| parts.foldrM (fun p rest => `($p ++ $rest)) (← `([]))
  let inst := global (declName ++ (if events then `instEvents else `instErrors))
  cmds := cmds.push (← liftMacroM <|
    if events then `(command| instance $inst:ident : Omegyu.Events $T := ⟨$all⟩)
    else `(command| instance $inst:ident : Omegyu.Errors $T := ⟨$all⟩))
  cmds := cmds ++ (← liftMacroM (mirror events info subs))
  return (cmds, eventLinks events info subs)

/-- `deriving Events`. -/
def eventsHandler (declNames : Array Name) : CommandElabM Bool := do
  for declName in declNames do
    let (cmds, links) ← liftTermElabM (declarations true declName)
    elabLinked links cmds
  return true

/-- `deriving Errors`. -/
def errorsHandler (declNames : Array Name) : CommandElabM Bool := do
  for declName in declNames do
    let (cmds, links) ← liftTermElabM (declarations false declName)
    elabLinked links cmds
  return true

initialize
  registerDerivingHandler ``Storable storableHandler
  registerDerivingHandler ``Value valueHandler
  registerDerivingHandler ``Events eventsHandler
  registerDerivingHandler ``Errors errorsHandler

end Omegyu.Deriving
