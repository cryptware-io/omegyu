import Omegyu.Dsl.Deriving.Basic

/-!
# Values, constructors and typed eliminators for products and sums
-/

namespace Omegyu.Deriving

open Lean Elab Command Meta Term

/-- The instances of the types of fields that mention a parameter. -/
def Info.values (info : Info) : MacroM Binders := do
  let mut bs := #[]
  for k in [0:info.opens.size] do
    bs := bs.push (← `(bracketedBinder| {$(nth "τ" k) : Omegyu.Ty}))
    bs := bs.push (← `(bracketedBinder| [Omegyu.Value $(info.opens[k]!) $(nth "τ" k)]))
  return bs

/-- The type of a field's member. -/
def Field.ty (f : Field) : MacroM Term :=
  match f.slot, f.tau with
  | some k, _ => `($(nth "τ" k))
  | none, some τ => pure τ
  | none, none => `((Omegyu.Ty.of $f.stx))

/-- The type code holds a field's value as: `C.Expr a… V` for a structure
`C` deriving `Value`, an expression otherwise. -/
def Field.codeType (f : Field) (V : Ident) : MacroM Term := do
  match f.code with
  | some c => return apply c #[V]
  | none => `(Omegyu.Expr $V $(← f.ty))

/-- Associate the generated namespace with its source type. The kernel
checks that field notation needs no new representation or conversion. -/
def Info.asExpr (info : Info) (T code : Term) (V : Ident) : MacroM Command := do
  let args ← info.implicits
  let opens ← info.values
  `(command| instance $(info.within `instAsExpr):ident $args* $opens* :
    Omegyu.AsExpr $T (Omegyu.Ty.of $T) (fun $V => $code) := ⟨.same⟩)

/-- The commands `deriving Value` writes for a structure. -/
def valueStruct (info : Info) : MacroM (Array Command) := do
  let ctor := info.ctors[0]!
  let n := ctor.fields.size
  let V := mkIdent `V
  let T := info.applied
  let implicits ← info.implicits
  let opens ← info.values
  let names : Array Term := ctor.fields.map fun f => quote (toString f.name)
  let ty ← `(Omegyu.Ty.tuple [$(← ctor.fields.mapM (·.ty)),*] [$names,*])
  let v := mkIdent `v
  let x := mkIdent `x
  let mut tuple ← `(())
  for f in ctor.fields.reverse do
    tuple ← `((Omegyu.toVal ($(mkCIdent (info.name ++ f.name)) $v), $tuple))
  let args ← (Array.range n).mapM fun i => do `(Omegyu.ofVal $(← valueAt x i))
  let code := info.within `Expr
  let codeOf := apply code (info.args.push V)
  let codeDef ← if info.params.isEmpty then
      `(command| abbrev $code ($V : Omegyu.Ty → Type) : Type := Omegyu.Expr $V (Omegyu.Ty.of $T))
    else
      `(command| abbrev $code $(← info.explicits)* ($V : Omegyu.Ty → Type) {τ : Omegyu.Ty}
          [Omegyu.Value $T τ] : Type := Omegyu.Expr $V τ)
  let mut cmds := #[
    ← `(command| instance $(info.within `instValue):ident $implicits* $opens* :
          Omegyu.Value $T $ty where
        toVal := fun $v => $tuple
        ofVal := fun $x => $(apply (mkCIdent ctor.name) args)),
    codeDef, ← info.asExpr T codeOf V]
  let fs := ctor.fields.map fun f => mkIdent f.name
  let codes ← ctor.fields.mapM (·.codeType V)
  let mut cons ← `(Omegyu.Expr.const (τ := Omegyu.Ty.unit) ())
  for f in fs.reverse do cons ← `(Omegyu.Expr.cons $f $cons)
  let binders ← (fs.zip codes).mapM fun (f, t) => `(bracketedBinder| ($f : $t))
  cmds := cmds.push (← `(command|
    def $(info.within (`Expr ++ `mk)) $implicits* $opens* {$V : Omegyu.Ty → Type} $binders* :
        $codeOf := $cons))
  let o := mkIdent `o
  for i in [0:n] do
    let f := ctor.fields[i]!
    let m ← member i
    let update := Name.mkSimple ("with" ++ (toString f.name).capitalize)
    cmds := cmds.push (← `(command|
      def $(info.within (`Expr ++ f.name)) $implicits* $opens* {$V : Omegyu.Ty → Type}
          ($o : $codeOf) : $(codes[i]!) :=
        Omegyu.Expr.get $m $o))
    cmds := cmds.push (← `(command|
      def $(info.within (`Expr ++ update)) $implicits* $opens* {$V : Omegyu.Ty → Type}
          ($o : $codeOf) ($x : $(codes[i]!)) : $codeOf :=
        Omegyu.Expr.set $m $o $x))
  return cmds

/-- The language's type of a constructor's fields, an alternative of a sum:
the empty tuple for none, the field's type for one, and the tuple of them,
with their names, for several. -/
def payloadTy (c : Ctor) : MacroM Term := do
  match c.fields.size with
  | 0 => `(Omegyu.Ty.unit)
  | 1 => c.fields[0]!.ty
  | _ =>
    let names : Array Term := c.fields.map fun f =>
      quote (if f.name.isAnonymous then "" else toString f.name)
    `(Omegyu.Ty.tuple [$(← c.fields.mapM (·.ty)),*] [$names,*])

/-- The value, or the pattern, of alternative `j` of `n` holding `t`: the
nested `Sum` that `Choice` is. -/
def injected (n j : Nat) (t : Term) : MacroM Term := do
  if n = 1 then return t
  let mut s ← if j + 1 < n then `(Sum.inl $t) else pure t
  for _ in [0:j] do s ← `(Sum.inr $s)
  return s

/-- A name for a type parameter that no parameter of the type has. -/
def unused (info : Info) : Ident :=
  let taken := info.params.map fun (x, _) => x.getId
  let n := [`α, `β, `γ, `ω].find? (!taken.contains ·) |>.getD `«result»
  mkIdent n

/-- A name for the operand a constructor installs that no parameter of the
type has. -/
def unusedOperand (info : Info) : Ident :=
  let taken := info.params.map fun (x, _) => x.getId
  mkIdent ([`ι, `κ, `θ].find? (!taken.contains ·) |>.getD `«installed»)

/-- Avoid a collision with a constructor called `mk` when generating one
arm per constructor. At least one of these names is unused. -/
def armsCtor (info : Info) : Ident := Id.run do
  let taken := info.ctors.map fun c => c.name.getString!
  if !taken.contains "mk" then return mkIdent `mk
  for i in [:taken.size] do
    let candidate := s!"mkArms{i}"
    if !taken.contains candidate then return mkIdent (.mkSimple candidate)
  unreachable!

/-- The commands `deriving Value` writes for an inductive. -/
def valueSum (info : Info) : MacroM (Array Command) := do
  let n := info.ctors.size
  let V := mkIdent `V
  let T := info.applied
  let implicits ← info.implicits
  let opens ← info.values
  let names : Array Term := info.ctors.map fun c => quote c.name.getString!
  let ty ← `(Omegyu.Ty.sum [$(← info.ctors.mapM payloadTy),*] [$names,*]
    $(quote info.name.getString!))
  let p := mkIdent `p
  let mut toArms : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  let mut ofArms : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for j in [0:n] do
    let c := info.ctors[j]!
    let k := c.fields.size
    let xs := (Array.range k).map (nth "x")
    let payload ← match k with
      | 0 => `(())
      | 1 => do `(Omegyu.toVal (τ := $(← payloadTy c)) $(xs[0]!))
      | _ => xs.foldrM (fun x rest => `((Omegyu.toVal $x, $rest))) (← `(()))
    toArms := toArms.push (← `(Parser.Term.matchAltExpr|
      | $(apply (mkCIdent c.name) xs) => $(← injected n j payload)))
    let built : Term ← match k with
      | 0 => pure (mkCIdent c.name)
      | 1 => do pure (apply (mkCIdent c.name) #[← `(Omegyu.ofVal (τ := $(← payloadTy c)) $p)])
      | _ => do
        pure (apply (mkCIdent c.name)
          (← (Array.range k).mapM fun i => do `(Omegyu.ofVal $(← valueAt p i))))
    let hole ← `(_)
    let pat ← injected n j (if k = 0 then hole else p)
    ofArms := ofArms.push (← `(Parser.Term.matchAltExpr| | $pat => $built))
  let code := info.within `Expr
  let codeOf := apply code (info.args.push V)
  let codeDef ← if info.params.isEmpty then
      `(command| abbrev $code ($V : Omegyu.Ty → Type) : Type := Omegyu.Expr $V (Omegyu.Ty.of $T))
    else
      `(command| abbrev $code $(← info.explicits)* ($V : Omegyu.Ty → Type) {τ : Omegyu.Ty}
          [Omegyu.Value $T τ] : Type := Omegyu.Expr $V τ)
  let v := mkIdent `v
  let x := mkIdent `x
  let mut cmds := #[
    ← `(command| instance $(info.within `instValue):ident $implicits* $opens* :
          Omegyu.Value $T $ty where
        toVal := fun $v => match $v:ident with $toArms:matchAlt*
        ofVal := fun $x => match $x:ident with $ofArms:matchAlt*),
    codeDef, ← info.asExpr T codeOf V]
  -- A constructor in code: its fields' expressions, injected.
  let unit ← `(Omegyu.Expr.const (τ := Omegyu.Ty.unit) ())
  for j in [0:n] do
    let c := info.ctors[j]!
    let fs := c.fields.mapIdx fun i f => if f.name.isAnonymous then nth "x" i else mkIdent f.name
    let codes ← c.fields.mapM (·.codeType V)
    let binders ← (fs.zip codes).mapM fun (f, t) => `(bracketedBinder| ($f : $t))
    let payload ← match fs.size with
      | 0 => pure unit
      | 1 => pure ⟨fs[0]!.raw⟩
      | _ => fs.foldrM (fun f rest => `(Omegyu.Expr.cons $f $rest)) unit
    cmds := cmds.push (← `(command|
      @[evm_simp] def $(info.within (`Expr ++ .mkSimple c.name.getString!)) $implicits* $opens*
          {$V : Omegyu.Ty → Type} $binders* : $codeOf :=
        Omegyu.Expr.un (Omegyu.UnOp.inj $(← member j)) $payload))
  -- The arms of a case analysis: a field for each constructor, named as it
  -- is, so that a structure instance lists them, completes them and names
  -- the one missing.
  let α := unused info
  let ι := unusedOperand info
  let arms := mkIdent `arms
  let mut fields : Array (TSyntax ``Parser.Command.structExplicitBinder) := #[]
  let mut bodies : Array Term := #[]
  for c in info.ctors do
    let short := mkIdent (.mkSimple c.name.getString!)
    let codes ← c.fields.mapM (·.codeType V)
    let mut armTy ← `(Omegyu.Code $V $ι $α)
    for (f, t) in (c.fields.zip codes).reverse do
      armTy ← if f.name.isAnonymous then `($t → $armTy) else `(($(mkIdent f.name) : $t) → $armTy)
    fields := fields.push (← `(Parser.Command.structExplicitBinder| ($short : $armTy)))
    let arm ← `($arms.$short:ident)
    let body ← match c.fields.size with
      | 0 => `(fun _ => Omegyu.Joins.join $arm)
      | 1 => `(fun $p => Omegyu.Joins.join ($arm $p))
      | k => do
        let args ← (Array.range k).mapM fun i => do `(Omegyu.Expr.get $(← member i) $p)
        `(fun $p => Omegyu.Joins.join $(apply arm args))
    bodies := bodies.push body
  let armsOf := apply (info.within `Arms) (info.args ++ #[V, ι, α])
  cmds := cmds.push (← `(command|
    structure $(info.within `Arms) $(← info.explicits)* $opens* ($V : Omegyu.Ty → Type)
        ($ι : Omegyu.Operand) ($α : Type) where
      $(armsCtor info):ident ::
      $[$fields:structExplicitBinder]*))
  let tuple ← bodies.foldrM (fun a rest => `(($a, $rest))) (← `(()))
  let e := mkIdent `e
  cmds := cmds.push (← `(command|
    @[evm_simp] def $(info.within (`Expr ++ `cases)) $implicits* $opens* {$V : Omegyu.Ty → Type}
        {$ι : Omegyu.Operand} {$α : Type} [Omegyu.Joins $V $α] ($e : $codeOf)
        ($arms : $armsOf) : Omegyu.Code $V $ι $α :=
      Omegyu.Joins.split (Omegyu.Expr.cases $e $tuple)))
  return cmds

/-- What `deriving Value` writes for an inductive, at the author's
declarations. -/
def sumLinks (info : Info) : Array Link := Id.run do
  let T := info.name
  let mut links := #[link (T ++ `instValue) T, link (T ++ `Expr) T s!"A `{T}` in code.",
    link (T ++ `Arms) T
      s!"The arms of a case analysis of a `{T}`: code for each constructor, given its fields.",
    link (T ++ `Expr ++ `cases) T
      s!"Runs the arm of the constructor a `{T}` holds on its fields, and names what it \
        computes: `x.cases \{ c := fun f => … }`, an arm for each constructor `c`."]
  for c in info.ctors do
    let short := Name.mkSimple c.name.getString!
    links := links.push (link (T ++ `Expr ++ short) c.name)
    links := links.push (link (T ++ `Arms ++ short) c.name)
  return links

/-- What `deriving Value` writes, at the author's declarations. -/
def valueLinks (info : Info) : Array Link := Id.run do
  let T := info.name
  let mut links := #[link (T ++ `instValue) T, link (T ++ `Expr) T s!"A `{T}` in code.",
    link (T ++ `Expr ++ `mk) T s!"A `{T}` in code, from its fields."]
  for f in info.ctors[0]!.fields do
    let update := Name.mkSimple ("with" ++ (toString f.name).capitalize)
    links := links.push (link (T ++ `Expr ++ f.name) (T ++ f.name))
    links := links.push (link (T ++ `Expr ++ update) (T ++ f.name)
      s!"The `{T}` with another `{f.name}`.")
  return links

end Omegyu.Deriving
