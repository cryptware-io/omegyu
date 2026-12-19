import Lean.Meta.Eval
import Omegyu.Dsl.Deriving
import Omegyu.Dsl.Interface

/-!
# Interfaces from structures

An interface is a Lean structure with a field for each method: its name is
the method's, its binders are the parameters, named for the ABI, of types
with a `Value` instance, and it gives `View α`, `Call α` or `Payable α`,
the method's mutability and result (`Unit` for none):

    structure IERC20 where
      totalSupply : View U256
      balanceOf (holder : Address) : View U256
      transfer (to : Address) (amount : U256) : Call Bool
      deriving Interface

`deriving Interface` writes what an author would otherwise write by hand:

* `IERC20.transfer.sig`, the method's signature, and `IERC20.interface`,
  the signatures in the order of the fields;
* `IERC20.transfer.Handler` and `IERC20.transfer.On State`, the method’s type
  for a separate definition, optionally taking a store before its parameters.
  Both retain the source types of parameters and replies for field notation.
* `IERC20.Impl.Given Terms`, `IERC20.transfer.Handler.Given Terms` and
  `IERC20.transfer.On.Given Terms State`, the same types for code that reads
  with `immutable` the `Terms` that its contract's constructor installs.  The
  plain types are code for every contract, which reads no installed value.
* `IERC20.Impl`, a structure with a field for each method holding its code,
  a Lean function of an expression for each parameter (`C.Expr V` for a
  type `C` deriving `Value`) to code of an expression of its result, and,
  for each view, a field `f_reads` holding the proof that its code only
  reads, which `reads_proof` finds when the implementation is built: so a
  method missing, a handler of another type and a view that writes are
  errors at the implementation, which name the method;
* `impl.module`, the part of a contract with exactly those methods, in
  order, built to implement `IERC20.interface`, which a contract made of it
  then declares (`Module.interfaces`);
* `IERC20.Handle V`, a contract called through the interface, with a
  function for each method: `token.transfer to amount` calls it and names
  what it returns, or runs it for what it does when it returns nothing; and,
  when a method is payable, `(weth.paying amount).deposit` calls it with
  ether.  `discard <| token.transfer to amount` runs a call for what it
  does: the same statement as running it without naming its value.  These
  functions are `evm_simp`, so a law's `simp only [evm_simp]` sees the call.

Each generated declaration has the range and the documentation of the
field it stands for, so go-to-definition on `transfer` in an
implementation or on `token.transfer` lands on the interface's field.

Refused with a message: a structure with parameters or parents, a field
that does not give `View α`, `Call α` or `Payable α`, a parameter or a
result of a type without a `Value` instance, a parameter whose type depends
on another, and two methods with one selector.  Solidity's overloads, two
methods of one name, have no structure; each needs a field of its own name.
-/

namespace Omegyu

/-- The result of a method that only reads: a view, which returns an `α`. -/
structure View (α : Type) : Type

/-- The result of a method that may change state and refuses ether, which
returns an `α`. -/
structure Call (α : Type) : Type

/-- The result of a method that may change state and takes ether, which
returns an `α`. -/
structure Payable (α : Type) : Type

namespace Deriving

open Lean Elab Command Meta Term

/-- The selector of a signature, as a number. -/
def selectorOf (sig : Sig) : Nat := (selector sig.name sig.params).toNat

/-- A method of an interface structure: its field, its parameters, its
result, whether that is `Unit`, and its mutability. -/
structure Entry where
  field : Name
  params : Array Field
  result : Field
  unit : Bool
  mutability : Mutability
  deriving Inhabited

/-- A parameter or a result, refused unless a call can carry it. -/
def readValue (S f : Name) (shown : MessageData) (name : Name) (t : Lean.Expr) :
    TermElabM Field := do
  if t.hasFVar then
    throwError "Interface: {shown} of `{S}.{f}` depends on another parameter or field"
  unless (← whnf (← inferType t)) == mkSort Level.one do
    throwError "Interface: {shown} of `{S}.{f}` is of `{t}`, which is not a type of values"
  let τ ← mkFreshExprMVar (some (mkConst ``Ty))
  if (← synthInstance? (mkApp2 (mkConst ``Value) t τ)).isNone then
    throwError "Interface: {shown} of `{S}.{f}` is of `{t}`, which has no `Value` instance, \
      so a call cannot carry it"
  let code ← codeOf t
  let tau ← if code.isSome then pure none else tyOf? t
  return { name, type := t, stx := ← delab t, slot := none, code, tau }

/-- The mutability a result marker gives. -/
def markerOf? : Name → Option Mutability
  | ``View => some .view
  | ``Call => some .nonpayable
  | ``Payable => some .payable
  | _ => none

/-- Reads an interface structure. -/
def readInterface (S : Name) : TermElabM (Array Entry) := do
  let env ← getEnv
  unless isStructure env S do
    throwError "Interface: `{S}` is not a structure; an interface is a structure with a field \
      for each method"
  unless (getStructureParentInfo env S).isEmpty do
    throwError "Interface: `{S}` extends another structure; compose interfaces by appending \
      the modules that implement them"
  let ind ← getConstInfoInduct S
  unless ind.numParams == 0 && ind.levelParams.isEmpty do
    throwError "Interface: `{S}` has parameters; an interface has none"
  let ctor ← getConstInfoCtor ind.ctors[0]!
  forallTelescope ctor.type fun fields _ => fields.mapM fun fv => do
    let f ← fv.fvarId!.getUserName
    forallTelescope (← inferType fv) fun xs body => do
      let params ← xs.mapIdxM fun i x => do
        let raw ← x.fvarId!.getUserName
        let name := if raw.hasMacroScopes then Name.anonymous else raw
        let shown := if raw.hasMacroScopes then m!"the parameter number {i + 1}"
          else m!"the parameter `{raw}`"
        readValue S f shown name (← inferType x)
      let body ← whnfR (← instantiateMVars body)
      let some marker := body.getAppFn.constName? |>.bind markerOf?
        | throwError "Interface: `{S}.{f}` gives `{body}`; a method gives `View α`, `Call α` or \
            `Payable α`"
      let α := body.appArg!
      let unit := α.isConstOf ``Unit || α.isConstOf ``PUnit
      let result ← readValue S f m!"the result" .anonymous α
      return { field := f, params, result, unit, mutability := marker }

/-- A name not among some others: `base`, or `base` primed. -/
partial def freshAmong (base : Name) (taken : Array Name) : Name :=
  if taken.contains base then freshAmong (base.appendAfter "'") taken else base

/-- A selector as eight hexadecimal digits. -/
def hex8 (n : Nat) : String :=
  let ds := Nat.toDigits 16 n
  "0x" ++ String.ofList (List.replicate (8 - ds.length) '0' ++ ds)

/-- The selectors of some signatures, evaluated. -/
unsafe def selectorsUnsafe (I : Name) : TermElabM (List Nat) :=
  evalExpr (List Nat) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
    (mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``Sig) (mkConst ``Nat) (mkConst ``selectorOf)
      (mkConst I))

/-- The selectors of the signatures of an interface, evaluated. -/
@[implemented_by selectorsUnsafe]
opaque selectorsOf (I : Name) : TermElabM (List Nat)

/-- The mutability as syntax. -/
def mutabilityStx : Mutability → MacroM Term
  | .view => `(Omegyu.Mutability.view)
  | .nonpayable => `(Omegyu.Mutability.nonpayable)
  | .payable => `(Omegyu.Mutability.payable)

/-- The signature of each method and the interface. -/
def signatures (S : Name) (es : Array Entry) : MacroM (Array Command) := do
  let mut cmds := #[]
  for e in es do
    let names : Array Term := e.params.map fun p =>
      quote (if p.name.isAnonymous then "" else p.name.toString (escape := false))
    let result ← if e.unit then `(Omegyu.Ty.unit) else e.result.ty
    cmds := cmds.push (← `(command|
      abbrev $(global (S ++ e.field ++ `sig)) : Omegyu.Sig :=
        { name := $(quote (e.field.toString (escape := false))),
          params := [$(← e.params.mapM (·.ty)),*],
          result := $result, mutability := $(← mutabilityStx e.mutability),
          names := [$names,*] }))
  let sigs := es.map fun e => global (S ++ e.field ++ `sig)
  cmds := cmds.push (← `(command|
    abbrev $(global (S ++ `interface)) : Omegyu.Interface := [$sigs,*]))
  return cmds

/-- The name of the field holding the proof that a view only reads. -/
def readsName (f : Name) : Name := .mkSimple (f.toString (escape := false) ++ "_reads")

/-- A typed reply keeps the same field notation as a typed argument. -/
def Entry.out (e : Entry) (V : Ident) : MacroM Term := do
  if e.unit then `(Unit) else e.result.codeType V

/-- The type of a method's code: a function of its parameters' expressions,
`C.Expr V` for a type `C` deriving `Value`, to code of its result, in a
contract whose constructor installs a value of `ι`. -/
def codeType (e : Entry) (V ι : Ident) : MacroM Term := do
  let mut t ← `(Omegyu.Code $V $ι $(← e.out V))
  for p in e.params.reverse do
    let pt ← p.codeType V
    t ← if p.name.isAnonymous then `($pt → $t) else `(($(mkIdent p.name) : $pt) → $t)
  return t

/-- The name for code that reads what a given constructor installs. -/
def given (n : Name) : Name := n ++ `Given

/-- The structure of the code of each method, the handlers it is and the
module it makes. Each type has two forms: the plain one is code for every
contract, and `Given T` is code that reads the `T` its constructor
installs. -/
def implementation (S : Name) (es : Array Entry) (V ι : Ident) : MacroM (Array Command) := do
  let mut fields : Array (TSyntax ``Parser.Command.structExplicitBinder) := #[]
  let mut types : Array Command := #[]
  for e in es do
    let f := mkIdent e.field
    let handler := global (given (S ++ e.field ++ `Handler))
    let on := global (given (S ++ e.field ++ `On))
    let body ← codeType e V ι
    types := types.push (← `(command|
      abbrev $handler ($ι : Omegyu.Operand) : Type 1 := {$V : Omegyu.Ty → Type} → $body))
    types := types.push (← `(command|
      abbrev $(global (S ++ e.field ++ `Handler)) : Type 1 :=
        {$ι : Omegyu.Operand} → $handler $ι))
    types := types.push (← `(command|
      abbrev $on ($ι : Omegyu.Operand) (α : Type) {σ : Omegyu.Shape}
          {T : (Omegyu.Ty → Type) → Type} [Omegyu.Storable α σ T] : Type 1 :=
        {$V : Omegyu.Ty → Type} → Omegyu.Store $V α → $body))
    types := types.push (← `(command|
      abbrev $(global (S ++ e.field ++ `On)) (α : Type) {σ : Omegyu.Shape}
          {T : (Omegyu.Ty → Type) → Type} [Omegyu.Storable α σ T] : Type 1 :=
        {$ι : Omegyu.Operand} → $on $ι α))
    fields := fields.push (← `(Parser.Command.structExplicitBinder| ($f : $handler $ι)))
    if e.mutability == .view then
      fields := fields.push (← `(Parser.Command.structExplicitBinder|
        ($(mkIdent (readsName e.field)) :
          Omegyu.Fn.All Omegyu.Stmt.ReadOnly
            (Omegyu.Sig.body $(global (S ++ e.field ++ `sig)) $f (V := Omegyu.Ty.denote)) :=
          by reads_proof)))
  let impl := mkIdent `impl
  let mut handlers ← `(Omegyu.Interface.Handlers.nil)
  let mut reads ← `(True.intro)
  for e in es.reverse do
    let sig := global (S ++ e.field ++ `sig)
    handlers ← `(Omegyu.Interface.Handlers.cons $sig $impl.$(mkIdent e.field):ident $handlers)
    let read ← if e.mutability == .view then
        `(fun _ => $impl.$(mkIdent (readsName e.field)):ident)
      else `(fun h => nomatch h)
    reads ← `(⟨$read, $reads⟩)
  let Impl := global (given (S ++ `Impl))
  return types ++ #[
    ← `(command| structure $Impl ($ι : Omegyu.Operand) : Type 1 where
          $[$fields:structExplicitBinder]*),
    ← `(command| abbrev $(global (S ++ `Impl)) : Type 1 := {$ι : Omegyu.Operand} → $Impl $ι),
    ← `(command| def $(global (given (S ++ `Impl) ++ `handlers)) {$ι : Omegyu.Operand}
          ($impl : $Impl $ι) : Omegyu.Interface.Handlers $ι $(global (S ++ `interface)) :=
        $handlers),
    ← `(command| def $(global (given (S ++ `Impl) ++ `module)) {$ι : Omegyu.Operand}
          ($impl : $Impl $ι) : Omegyu.Module $ι :=
        Omegyu.Interface.Handlers.module
          ($(global (given (S ++ `Impl) ++ `handlers)) $impl) $reads)]

/-- The handle, a function for each method and, when one is payable, the
handle with ether. -/
def handles (S : Name) (es : Array Entry) (V ι : Ident) : MacroM (Array Command) := do
  let H := global (S ++ `Handle)
  let P := global (S ++ `Handle ++ `Paying)
  let mut cmds := #[
    ← `(command| structure $H ($V : Omegyu.Ty → Type) where
          address : Omegyu.Expr $V Omegyu.Ty.address)]
  let payable := es.any (·.mutability == .payable)
  if payable then
    let amount := mkIdent `amount
    cmds := cmds.push (← `(command| structure $P ($V : Omegyu.Ty → Type) where
        address : Omegyu.Expr $V Omegyu.Ty.address
        amount : Omegyu.Expr $V Omegyu.Ty.u256))
    let h := mkIdent `handle
    cmds := cmds.push (← `(command|
      @[evm_simp] def $(global (S ++ `Handle ++ `paying)) {$V : Omegyu.Ty → Type} ($h : $H $V)
          ($amount : Omegyu.Expr $V Omegyu.Ty.u256) : $P $V :=
        ⟨$(mkIdent (`handle ++ `address)), $amount⟩))
  for e in es do
    let taken := e.params.map (·.name)
    let hName := freshAmong `handle taken
    let h := mkIdent hName
    let address : Term := ⟨(mkIdent (hName ++ `address)).raw⟩
    let xs := e.params.mapIdx fun i p => if p.name.isAnonymous then nth "x" i else mkIdent p.name
    let binders ← (xs.zip e.params).mapM fun (x, p) => do
      `(bracketedBinder| ($x : $(← p.codeType V)))
    let out ← e.out V
    let sig := global (S ++ e.field ++ `sig)
    let args : Array Term := xs.map fun x => ⟨x.raw⟩
    let gas := mkIdent (freshAmong `gas taken)
    let call := if e.unit then mkCIdent ``Sig.Options.exec else mkCIdent ``Sig.Options.invoke
    let opts ← `(Omegyu.Sig.withGas $sig $gas)
    cmds := cmds.push (← `(command|
      @[evm_simp] def $(global (S ++ `Handle ++ e.field)) {$V : Omegyu.Ty → Type}
          {$ι : Omegyu.Operand} ($h : $H $V)
          $binders* ($gas : Omegyu.CallGas := .all) : Omegyu.Code $V $ι $out :=
        $(apply call (#[opts, address] ++ args))))
    if e.mutability == .payable then
      let paying ← `(Omegyu.Sig.paying $sig $(mkIdent (hName ++ `amount)) $gas)
      cmds := cmds.push (← `(command|
        @[evm_simp] def $(global (S ++ `Handle ++ `Paying ++ e.field)) {$V : Omegyu.Ty → Type}
            {$ι : Omegyu.Operand} ($h : $P $V) $binders* ($gas : Omegyu.CallGas := .all) :
            Omegyu.Code $V $ι $out :=
          $(apply call (#[paying, address] ++ args))))
  return cmds
where
  apply (f : Ident) (args : Array Term) : Term := Deriving.apply ⟨f.raw⟩ args

/-- The signatures, at the fields they stand for. -/
def signatureLinks (S : Name) (es : Array Entry) : Array Link :=
  #[link (S ++ `interface) S (some s!"The signatures of `{S}`, in the order of its fields.")] ++
    es.map fun e => link (S ++ e.field ++ `sig) (S ++ e.field)

/-- The implementation, at the fields it stands for. -/
def implementationLinks (S : Name) (es : Array Entry) : Array Link := Id.run do
  let Impl := given (S ++ `Impl)
  let mut links := #[
    link Impl S (some s!"An implementation of `{S}` that reads what its contract's \
      constructor installs: the code of each method, and the proof that each view only reads."),
    link (S ++ `Impl) S (some s!"An implementation of `{S}` for every contract: the code of \
      each method, and the proof that each view only reads. It reads nothing a constructor \
      installs; `{S}.Impl.Given T` reads a `T`."),
    link (Impl ++ `handlers) S (some s!"The code of each method of `{S}`, in order."),
    link (Impl ++ `module) S (some s!"The part of a contract an implementation of `{S}` \
      is: its methods, in order, built to implement `{S}.interface`.")]
  for e in es do
    links := links.push (link (S ++ e.field ++ `Handler) (S ++ e.field))
    links := links.push (link (given (S ++ e.field ++ `Handler)) (S ++ e.field))
    links := links.push (link (S ++ e.field ++ `On) (S ++ e.field))
    links := links.push (link (given (S ++ e.field ++ `On)) (S ++ e.field))
    links := links.push (link (Impl ++ e.field) (S ++ e.field))
    if e.mutability == .view then
      links := links.push (link (Impl ++ readsName e.field) (S ++ e.field)
        (some s!"The proof that `{e.field}`, a view, only reads, which `reads_proof` finds."))
  return links

/-- The handle, at the fields it stands for. -/
def handleLinks (S : Name) (es : Array Entry) : Array Link := Id.run do
  let mut links := #[
    link (S ++ `Handle) S (some s!"A contract called through `{S}`: its address, in code."),
    link (S ++ `Handle ++ `address) S (some "The contract's address.")]
  if es.any (·.mutability == .payable) then
    links := links ++ #[
      link (S ++ `Handle ++ `Paying) S (some s!"A contract called through `{S}` with ether."),
      link (S ++ `Handle ++ `Paying ++ `address) S (some "The contract's address."),
      link (S ++ `Handle ++ `Paying ++ `amount) S (some "The ether a call carries."),
      link (S ++ `Handle ++ `paying) S (some "The contract, to be called with ether by a \
        payable method.")]
  for e in es do
    links := links.push (link (S ++ `Handle ++ e.field) (S ++ e.field))
    if e.mutability == .payable then
      links := links.push (link (S ++ `Handle ++ `Paying ++ e.field) (S ++ e.field))
  return links

/-- `deriving Interface`. -/
def interfaceHandler (declNames : Array Name) : CommandElabM Bool := do
  for S in declNames do
    let es ← liftTermElabM (readInterface S)
    let taken := es.flatMap fun e => e.params.map (·.name)
    let V := mkIdent (freshAmong `V taken)
    let ι := mkIdent (freshAmong `ι taken)
    elabLinked (signatureLinks S es) (← liftMacroM (signatures S es))
    let sels ← liftTermElabM (selectorsOf (S ++ `interface))
    for i in [0:es.size] do
      for j in [i + 1:es.size] do
        if sels[i]! == sels[j]! then
          throwError "Interface: `{S}.{es[i]!.field}` and `{S}.{es[j]!.field}` have one \
            selector, {hex8 sels[i]!}, so a call cannot tell them apart"
    elabLinked (implementationLinks S es) (← liftMacroM (implementation S es V ι))
    elabLinked (handleLinks S es) (← liftMacroM (handles S es V ι))
  return true

initialize registerDerivingHandler ``Omegyu.Interface interfaceHandler

end Deriving

end Omegyu
