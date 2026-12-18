import Omegyu.Dsl.Notation

/-!
# Root placement

`deriving Storage` binds a record of persistent and transient roots
to slots. Each root gets its physical shape from `Storable`.
-/

namespace Omegyu.Deriving

open Lean Elab Command Meta Term

private def recordInfo (name : Name) (what : String) : TermElabM Info := do
  let info ← read name what
  unless info.isStruct && info.params.isEmpty do
    throwError "{what} expects a structure without parameters"
  return info

private def storageCommands (info : Info) : TermElabM (Array Command) := do
  let mut fields : Array (TSyntax ``Parser.Command.structExplicitBinder) := #[]
  let mut roots := #[]
  let mut placed := #[]
  let mut descriptions := #[]
  let mut args := #[]
  let mut values := #[]
  let world := mkIdent `world
  let V := mkIdent `V
  for f in info.ctors[0]!.fields do
    let ns := f.type.isAppOf ``AtNamespace
    let xs := f.type.getAppArgs
    let (slot?, ty, region) ←
      if ns || f.type.isAppOf ``AtSlot then do
        let base ← delab xs[0]!
        let slot ← if ns then `(Omegyu.Layout.namespaceSlot $base) else pure base
        pure (some slot, ← delab xs[1]!, ← delab xs[2]!)
      else if f.type.isAppOf ``Transient then
        pure (none, ← delab xs[0]!, ← `(Omegyu.Region.transient))
      else
        pure (none, f.stx, ← `(Omegyu.Region.persistent))
    let root := info.within (`Roots ++ f.name)
    let key := quote (toString (info.name ++ f.name))
    let field ← `(Omegyu.StorageInfo.field $(quote f.name.getString!) (Omegyu.StorageInfo.of $ty))
    let (choice, annotated) ← match slot? with
      | some slot => pure (← `(some $slot), ← `(Omegyu.StorageInfo.pinned $slot $field))
      | none => pure (← `(none), field)
    roots := roots.push (← `(command|
      @[evm_simp] def $root : Omegyu.Root (Omegyu.Shape.of $ty) :=
        ⟨$key, $region, $annotated⟩))
    descriptions := descriptions.push (← `(Omegyu.Root.description $root))
    placed := placed.push (← `((Omegyu.Root.decl $root, $choice)))
    fields := fields.push (← `(Parser.Command.structExplicitBinder|
      ($(mkIdent f.name) : Omegyu.Store $V $ty)))
    args := args.push (← `(Omegyu.Storable.store $ty (Omegyu.Root.ref $root)))
    values := values.push (← `(Omegyu.State.as $world $ty (Omegyu.Root.place $root)))
  let at_ := info.within `At
  let layout := info.within `layout
  let store := info.within `store
  return roots ++ #[
    ← `(command| structure $at_ ($V : Omegyu.Ty → Type) where
      $[$fields:structExplicitBinder]*),
    ← `(command| def $layout : Omegyu.Layout :=
      { placed := Omegyu.Layout.propose [$placed,*], descriptions := [$descriptions,*] }),
    ← `(command| @[evm_simp] def $store {$V : Omegyu.Ty → Type} : $at_ $V :=
      $(apply (info.within (`At ++ `mk)) args)),
    ← `(command| def $(info.within `read) ($world : Omegyu.State) : $(info.applied) :=
      $(apply (mkCIdent info.ctors[0]!.name) values)),
    ← `(command| instance : Omegyu.Storage $(info.applied) $at_ := ⟨$layout, $store⟩)]

private def deriveRecord (what : String) (commands : Info → TermElabM (Array Command))
    (names : Array Name) : CommandElabM Bool := do
  for name in names do
    let (info, cmds) ← liftTermElabM do
      let info ← recordInfo name what
      return (info, ← commands info)
    let links := info.ctors[0]!.fields.map fun f =>
      link (info.name ++ `At ++ f.name) (info.name ++ f.name)
    elabLinked links cmds
  return true

initialize
  registerDerivingHandler ``Storage (deriveRecord "deriving Storage" storageCommands)

end Omegyu.Deriving
