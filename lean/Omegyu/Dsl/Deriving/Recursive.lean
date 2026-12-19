import Omegyu.Dsl.Deriving.Value
import Omegyu.Dsl.Box.Repeated
import Omegyu.Logic.Box.Family
import Omegyu.Std.Storage.Packing.Measured

/-!
# Deriving a finite signature for recursive values

Each vertex is a possible root of a subtree. Put their constructors
in one sum, retaining the owner of each alternative. A field either
contains no recursive positions or names a previously described layer.
The same signature drives host conversion, builders, typed case analysis,
runtime validation and the measured storage format.
-/

namespace Omegyu.Deriving

open Lean Elab Command Meta Term

/-! ## One layer of a recursive value -/

def Info.boxed (info : Info) : Bool :=
  info.vertices.size > 1 || info.ctors.any fun c => c.fields.any fun f => f.position != .payload

private def parts (info : Info) : List Name :=
  ((info.ctors.toList.flatMap fun c => c.fields.toList).filterMap fun f =>
    match f.position with
    | .nested id => some id
    | _ => none).eraseDups

private def Info.specialize (info : Info) (id : Name) : MacroM Term := do
  let mut t : Term := global id
  for (a, _) in info.params do t ← `($t ($a:ident := $a))
  return t

/-- Keep the author's constructor names wherever unambiguous. -/
private def Info.label (info : Info) (c : Ctor) : Name := Id.run do
  let name := c.name.getString!
  if (info.ctors.filter (·.name.getString! == name)).size == 1 then return .mkSimple name
  let owner := c.owner
  let stem := s!"{c.name.getPrefix.getString!}_{name}_{owner}"
  for n in [:info.ctors.size + 1] do
    let candidate := if n == 0 then stem else s!"{stem}_{n}"
    if info.ctors.all (·.name.getString! != candidate) then
      return .mkSimple candidate
  unreachable!

private def hostType (g : Info) : Term := apply (g.within `Host) g.args

private def injection (g : Info) (i : Nat) : Ident :=
  g.within (`Host ++ (nth "sort" i).getId)

/-- A disjoint union is needed only for the host fold. On the wire
and in storage, the flat constructor tag already determines its owner. -/
private def hostCommands (g : Info) : MacroM (Array Command) := do
  let impl ← g.implicits
  let host := hostType g
  let rank := g.within `rank
  let mut ctors : Array (TSyntax ``Parser.Command.ctor) := #[]
  let mut measures : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  let mut members := #[]
  let x := mkIdent `x
  for v in g.vertices, i in [:g.vertices.size] do
    let inj := injection g i
    ctors := ctors.push (← `(Parser.Command.ctor| | $(nth "sort" i):ident (v : $(v.input))))
    measures := measures.push (← `(Parser.Term.matchAltExpr| | $inj:ident y => sizeOf y))
    let mut sels : Array (TSyntax ``Parser.Term.matchAlt) := #[]
    for j in [:g.vertices.size] do
      sels := sels.push (← if i == j then
          `(Parser.Term.matchAltExpr| | $(injection g j):ident y => some y)
        else `(Parser.Term.matchAltExpr| | $(injection g j):ident _ => none))
    members := members.push (← `(command| @[simp] theorem $(global (v.name ++ `rank_inject))
        $impl* (a : $(v.input)) : $rank ($inj a) = sizeOf a := rfl))
    members := members.push (← `(command| def $(global (v.name ++ `sortIn)) $impl* :
        Omegyu.Box.SortIn $host $(v.input) (fun y n => $rank y = n) where
      inject := $inj
      select := fun $x => match $x:ident with $sels:matchAlt*
      exact := by intro y a; cases y <;> simp
      measure := fun _ _ h => h.symm))
  return #[
    ← `(command| inductive $(g.within `Host) $(← g.explicits)* where $ctors:ctor*),
    ← `(command| noncomputable def $rank $impl* ($x : $host) : Nat :=
      match $x:ident with $measures:matchAlt*)]
    ++ members

private def nodeType (info : Info) : MacroM Command := do
  let mut ctors : Array (TSyntax ``Parser.Command.ctor) := #[]
  for c in info.ctors do
    let short := mkIdent (info.label c)
    let binders ← c.fields.mapIdxM fun i f => do
      let name := if f.name.isAnonymous then nth "x" i else mkIdent f.name
      let t ← match f.position with
        | .payload => pure f.stx
        | .nested id => pure (apply (global (id ++ `Node)) info.args)
      `(bracketedBinder| ($name : $t))
    ctors := ctors.push (← `(Parser.Command.ctor| | $short:ident $binders:bracketedBinder*))
  `(command| inductive $(info.within `Node) $(← info.explicits)* where
      $ctors:ctor*
      deriving Omegyu.Value)

/-- Host encoding and expression construction assemble exactly the same
layer. Only the representation of the label changes. -/
private def layer (ctor : Term) (fields : Array Field) (xs : Array Ident)
    (code : Bool) : MacroM Term := do
  let mut out ← `(Omegyu.Box.Layer.pure $ctor)
  for f in fields, x in xs do
    let arg ← match f.position with
      | .payload => `(Omegyu.Box.Layer.pure $x)
      | .nested id =>
        if code then `($(global (id ++ `buildLayer)) $x)
        else `($(global (id ++ `project)) $x)
    out ← `(Omegyu.Box.Layer.ap $out $arg)
  return out

/-- Compose the inverse for a field with the preceding fields. -/
private def fieldPost (info : Info) (host input : Term) : MacroM Command := do
  let node := apply (info.within `Node) info.args
  let read := info.within `readNode
  let project := info.within `project
  let inv := info.within `read_project
  `(command| theorem $(info.within `post) $(← info.implicits)*
      {Z : Type} {v : $input} {l : Omegyu.Box.Layer ($node → Z) $host} {q : Array $host → Z → Prop}
      (prev : l.Post (fun ns f => ∀ i, $read ns i = some v → q ns (f i))) :
      (l.ap ($project v)).Post q := Omegyu.Box.Layer.post_ap ($inv v) prev)

private def boxedValue (info : Info) (g : Info) (input : Option Term) : MacroM (Array Command) := do
  let host := hostType g
  let rank := g.within `rank
  let node := apply (info.within `Node) info.args
  let T := input.getD host
  let impl ← info.implicits
  let project := info.within `project
  let co := info.within `coalgebra
  let step := info.within `readNode
  let inv := info.within `read_project
  let x := mkIdent `x
  let acc := mkIdent `acc
  let mut enc : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  let mut dec : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for c in info.ctors do
    let ctor := info.within (`Node ++ info.label c)
    let xs := (Array.range c.fields.size).map (nth "a")
    let args := c.fields.mapIdx fun i f => if f.position == .payload then xs[i]! else nth "b" i
    let write ← layer ctor c.fields xs false
    let wrap := fun (term : Term) =>
      if input.isSome then term else apply (injection g c.owner) #[term]
    let mut read ← `(some $(wrap (apply (mkCIdent c.name) args)))
    for i in (Array.range c.fields.size).reverse do
      let a := xs[i]!
      let b := args[i]!
      match c.fields[i]!.position with
      | .payload => pure ()
      | .nested id =>
        read ← `(Option.bind ($(global (id ++ `readNode)) $acc $a) (fun $b => $read))
    enc := enc.push (← `(Parser.Term.matchAltExpr| | $(wrap (apply (mkCIdent c.name) xs)) => $write))
    dec := dec.push (← `(Parser.Term.matchAltExpr| | $(apply ctor xs) => $read))
  let smaller := info.within `smaller
  -- Membership can have one disjunct per field.
  let width := info.ctors.foldl (fun n c => max n c.fields.size) 1
  let mut measures := #[]
  for sub in parts info do
    measures := measures.push (global (sub ++ `smaller))
  -- Choose a law by the field's position. Asking unification to try every
  -- law unfolds the nested products on each failed match.
  let cases ← if input.isSome then `(tactic| cases v)
    else `(tactic| cases v <;> rename_i w <;> cases w)
  let mut proof ← `(tactic| $cases:tactic <;> simp only [$project:term])
  for c in info.ctors do
    let mut arm ← `(tactic| (apply Omegyu.Box.Layer.post_pure; intros; simp_all [$step:term]))
    for f in c.fields do
      let law := match f.position with
        | .payload => mkCIdent ``Omegyu.Box.Layer.post_value
        | .nested id => global (id ++ `post)
      arm ← `(tactic| (apply $law:ident; $arm:tactic))
    proof ← `(tactic| ($proof:tactic; focus $arm:tactic))
  let desc ← if input.isSome then `($rank y ≤ sizeOf v) else `($rank y < $rank v)
  let mut cmds := #[
    ← `(command| def $project $impl* ($x : $T) : Omegyu.Box.Layer $node $host :=
      match $x:ident with $enc:matchAlt*),
    ← `(command| theorem $smaller $impl* (v : $T) (y : $host)
        (h : y ∈ (Omegyu.Box.Layer.children ($project v))) : $desc := by
      $cases:tactic <;> simp [$project:term, Omegyu.Box.Layer.pure, Omegyu.Box.Layer.ap] at h ⊢
      all_goals grind (splits := $(quote width)) only [$[→ $measures:ident],*]),
    ← `(command| def $step $impl* ($acc : Array $host) ($x : $node) : Option $T :=
      match $x:ident with $dec:matchAlt*),
    ← `(command| theorem $inv $impl* (v : $T) :
        Omegyu.Box.Layer.Post ($project v) (fun vs n => $step vs n = some v) := by
      $proof:tactic)]
  if input.isSome then
    cmds := cmds.push (← fieldPost info host T)
  else
    cmds := cmds.push (← `(command| def $co $impl* : Omegyu.Box.Coalgebra $host $node where
      project := $project
      finite := ⟨$rank, $smaller⟩))
  return cmds

/-- Find finite inhabitants by closure over constructor dependencies.
A sort with no leaf of its own can terminate through a different sort. -/
private def blanks (g : Info) : MacroM (Array Command) := do
  let impl ← g.implicits
  let opens ← g.values
  let mut known : Array Name := #[]
  let mut cmds := #[]
  let inputs := (g.nested.map fun p => (p.name, p.input, p.shape)) ++
    (g.vertices.map fun v => (v.name, v.input, FragmentShape.constructors v.ctors))
  for _ in [:inputs.size] do
    let start := known.size
    for (name, t, form) in inputs do
      if known.contains name then continue
      let default? ← match form with
        | .group _ arr | .series arr _ => do
          let val ← if arr then `(#[]) else `([])
          pure (some val)
        | .edge i => do
          let v := g.vertices[i]!.name
          if known.contains v then pure (some (← g.specialize (v ++ `blank))) else pure none
        | .constructors ctors => do
          let some c := ctors.find? (fun c => c.fields.all fun f =>
            match f.position with
            | .payload => true
            | .nested n => known.contains n) | pure none
          let args ← c.fields.mapM fun f => match f.position with
            | .nested n => g.specialize (n ++ `blank)
            | .payload => do `(Omegyu.ofVal (Omegyu.Ty.zero $(← f.ty)))
          pure (some (apply (mkCIdent c.name) args))
      let some val := default? | continue
      cmds := cmds.push (← `(command| def $(global (name ++ `blank)) $impl* $opens* : $t := $val))
      known := known.push name
    if start == known.size then break
  for v in g.vertices do
    if v.exported && !known.contains v.name then
      Macro.throwError s!"deriving Value: no finite constructor for {v.name}"
  return cmds

private def rootValue (g : Info) (v : Vertex) (i : Nat) : MacroM (Array Command) := do
  let info : Info := { g with name := v.name }
  let T := v.input
  let impl ← g.implicits
  let opens ← g.values
  let emit := info.within `emitNodes
  let decode := info.within `decode?
  let node := apply (g.within `Node) g.args
  let co := g.within `coalgebra
  let inv := g.within `read_project
  let step := g.within `readNode
  let incl ← g.specialize (v.name ++ `sortIn)
  let x := mkIdent `x
  let τ ← `(Omegyu.Ty.array (Omegyu.Ty.of $node))
  return #[
    ← `(command| def $emit $impl* ($x : $T) : Array $node → Array $node :=
      Omegyu.Box.Coalgebra.emit $co ($(injection g i) $x)),
    ← `(command| def $decode $impl* ($x : List $node) : Option $T :=
      Option.bind (Omegyu.Box.decode? $step $x) (Omegyu.Box.SortIn.select $incl)),
    ← `(command| theorem $(info.within `decode_emit) $impl* ($x : $T)
        (bound : ($emit $x #[]).size ≤ 2 ^ 256) : $decode ($emit $x #[]).toList = some $x := by
      unfold $decode:ident $emit:ident
      rw [Omegyu.Box.Coalgebra.decode_emit $co $inv _ bound]
      rfl),
    ← `(command| instance $(info.within `instValue):ident $impl* $opens* :
        Omegyu.Value $T $τ where
      toVal := fun $x => Omegyu.toVal ($emit $x #[])
      ofVal := fun $x => Option.getD ($decode (Omegyu.ofVal $x)) $(info.within `blank))]

/-- A child is a checked arena index. Other fields have their ordinary
value layouts, including records, sums and type parameters. -/
private def nodeFormat (info : Info) (τ : Term) : MacroM Command := do
  let name := info.within `nodeFormat
  let mut alts ← `(Omegyu.Std.Packing.Members.nil)
  for c in info.ctors.reverse do
    let fs ← c.fields.mapM fun f => do
      match f.position with
      | .nested id =>
        let mut fmt : Term := global (id ++ `nodeFormat)
        for (arg, _) in info.params do fmt ← `($fmt ($arg:ident := $arg))
        pure fmt
      | .payload => `(Omegyu.Std.Packing.Measured.value $(← f.ty))
    let payload ← match fs.size with
      | 1 => pure fs[0]!
      | _ => do
        let names : Array Term := c.fields.mapIdx fun i f =>
          quote (if f.name.isAnonymous then toString (nth "x" i).getId else f.name.getString!)
        let parts ← fs.foldrM (fun t rest => `(Omegyu.Std.Packing.Members.cons $t $rest))
          (← `(Omegyu.Std.Packing.Members.nil))
        `(Omegyu.Std.Packing.Members.tuple $parts [$names,*])
    alts ← `(Omegyu.Std.Packing.Members.cons $payload $alts)
  let names : Array Term := info.ctors.map fun c => quote (info.label c).getString!
  let impl ← info.implicits
  let opens ← info.values
  `(command| def $name $impl* $opens* :
      Omegyu.Std.Packing.Measured $τ :=
    Omegyu.Std.Packing.Members.sum $alts [$names,*] "Node")

private def partNode (g : Info) (p : Fragment) : MacroM Command := do
  let info : Info := { g with name := p.name }
  let n ← match p.shape with
    | .edge _ => `(Omegyu.U256)
    | .group .. => `(Omegyu.U256 × Omegyu.U256)
    | .series _ id => `(List $(apply (global (id ++ `Node)) g.args))
    | .constructors cs => return ← nodeType { info with ctors := cs }
  `(command| abbrev $(info.within `Node) $(← info.explicits)* : Type := $n)

/-- Every recursive position, from a single edge to a sequence of
records, provides the same field algebra and inverse. -/
private def fieldFamily (g : Info) (p : Fragment) : MacroM (Array Command) := do
  let info : Info := { g with name := p.name }
  let host := hostType g
  let rank := g.within `rank
  let input := p.input
  let impl ← g.implicits
  let node := apply (info.within `Node) g.args
  let family := info.within `family
  let use ← g.specialize (p.name ++ `family)
  let project := info.within `project
  let read := info.within `readNode
  let inv := info.within `read_project
  let spec ← match p.shape with
    | .edge i => `(Omegyu.Box.Family.one $(← g.specialize (g.vertices[i]!.name ++ `sortIn)))
    | .group i array => do
      let f ← `(Omegyu.Box.Family.group $(← g.specialize (g.vertices[i]!.name ++ `sortIn)))
      if array then `(Omegyu.Box.Family.array $f) else pure f
    | .series array item => do
      let f ← `(Omegyu.Box.Family.list $(← g.specialize (item ++ `family)))
      if array then `(Omegyu.Box.Family.array $f) else pure f
    | .constructors cs => do
      let cmds ← boxedValue { info with ctors := cs } g (some input)
      return cmds.push (← `(command| def $family $impl* :
          Omegyu.Box.Family $host $input $node (fun y n => $rank y = n) :=
        ⟨$project, $read, fun a y h n hn => hn ▸ $(info.within `smaller) a y h, $inv⟩))
  return #[
    ← `(command| def $family $impl* : Omegyu.Box.Family $host $input $node (fun y n => $rank y = n) := $spec),
    ← `(command| def $project $impl* : $input → Omegyu.Box.Layer $node $host :=
      Omegyu.Box.Family.project $use),
    ← `(command| def $read $impl* : Array $host → $node → Option $input :=
      Omegyu.Box.Family.read $use),
    ← `(command| theorem $(info.within `smaller) $impl* (v : $input) (y : $host)
        (h : y ∈ (Omegyu.Box.Layer.children ($project v))) : $rank y ≤ sizeOf v :=
      Omegyu.Box.Family.smaller $use v y h _ rfl),
    ← `(command| theorem $inv $impl* (v : $input) :
        Omegyu.Box.Layer.Post ($project v) (fun vs n => $read vs n = some v) :=
      Omegyu.Box.Family.inverse $use v),
    ← fieldPost info host input]

/-- Interpret each recursive field using the caller's child operation.
Pattern matching gets lazy cursors. A structural fold gets computed values. -/
private def boxedCode (g info : Info) (nested : Bool) : MacroM (Array Command) := do
  let impl ← info.implicits
  let expl ← info.explicits
  let opens ← info.values
  let root ← `(Omegyu.Ty.of $(apply (g.within `Node) g.args))
  let node := apply (info.within `Node) info.args
  let τ ← `(Omegyu.Ty.of $node)
  let layout ← nodeFormat info τ
  let V := mkIdent `V
  let ι := unusedOperand g
  let C := mkIdent `Child
  let R := mkIdent `Result
  let x := mkIdent `value
  let a := mkIdent `arms
  let get := mkIdent `child
  let limit := mkIdent `limit
  let mut fields : Array (TSyntax ``Parser.Command.structExplicitBinder) := #[]
  let mut arms : Array (TSyntax ``Parser.Term.structInstField) := #[]
  let mut checks : Array (TSyntax ``Parser.Term.structInstField) := #[]
  for ctor in info.ctors do
    let short := mkIdent (info.label ctor)
    let mut t ← `(Omegyu.Code $V $ι $R)
    for f in ctor.fields.reverse do
      let ft ← match f.position with
        | .payload => f.codeType V
        | .nested id =>
          pure (apply (global (id ++ `View)) (info.args ++ #[(V : Term), (ι : Term), C]))
      t ← `($ft → $t)
    fields := fields.push (← `(Parser.Command.structExplicitBinder| ($short : $t)))
    let xs := (Array.range ctor.fields.size).map (nth "arg")
    let ys := ctor.fields.mapIdx fun i f => if f.position == .payload then xs[i]! else nth "rec" i
    let mut body := apply (← `($a.$short:ident)) ys
    let mut check ← `(pure ())
    for i in (Array.range xs.size).reverse do
      match ctor.fields[i]!.position with
      | .payload => pure ()
      | .nested id =>
        let validate ← info.specialize (id ++ `checkNode)
        let openItem ← info.specialize (id ++ `openItem)
        let arg := xs[i]!
        body ← `(Bind.bind ($openItem $limit $arg $get) (fun $(ys[i]!) => $body))
        -- Validate a lazy field before giving it to an arm. Its views
        -- refer to exactly those labels, including items reached by index.
        if !nested then
          let some part := g.nested.find? (·.name == id) | unreachable!
          match part.shape with
          | .edge _ | .group .. => pure ()
          | .constructors _ | .series .. =>
            body ← `(Bind.bind ($validate $limit $arg) (fun _ => $body))
        check ← `(Bind.bind ($validate $limit $arg) (fun _ => $check))
    for i in (Array.range xs.size).reverse do
      body ← `(fun $(xs[i]!) => $body)
      check ← if ctor.fields[i]!.position != .payload then `(fun $(xs[i]!) => $check)
        else `(fun _ => $check)
    arms := arms.push (← `(Parser.Term.structInstField| $short:ident := $body))
    checks := checks.push (← `(Parser.Term.structInstField| $short:ident := $check))
  let armsOf := fun (c r : Term) =>
    apply (info.within `Arms) (info.args ++ #[(V : Term), (ι : Term), c, r])
  let unpack := info.within `unpack
  let mut dispatch : Term := info.within (`Node ++ `Expr ++ `cases)
  for (id, _) in info.params do
    dispatch ← `($dispatch ($id:ident := $id))
  let validate := info.within `checkNode
  let mut cmds := #[layout,
    ← `(command| structure $(info.within `Arms) $expl* $opens* ($V : Omegyu.Ty → Type)
        ($ι : Omegyu.Operand) ($C $R : Type) where
      $(armsCtor info):ident ::
      $[$fields:structExplicitBinder]*),
    ← `(command| def $unpack $impl* $opens* {$V : Omegyu.Ty → Type} {$ι : Omegyu.Operand}
        {$C $R : Type}
        [Omegyu.Joins $V $R] ($a : $(armsOf C R)) ($limit : Omegyu.Box.Scope $V $ι)
        ($x : Omegyu.Expr $V $τ)
        ($get : Omegyu.Expr $V .u256 → Omegyu.Code $V $ι $C) : Omegyu.Code $V $ι $R :=
      $dispatch $x { $arms:structInstField,* }),
    ← `(command| def $validate $impl* $opens* {$V : Omegyu.Ty → Type} {$ι : Omegyu.Operand}
        ($limit : Omegyu.Box.Scope $V $ι) ($x : Omegyu.Expr $V $τ) : Omegyu.Code $V $ι Unit :=
      $dispatch $x { $checks:structInstField,* })]
  unless nested do
    -- A fold written apart from its use has two forms, like an action: the
    -- plain one runs in every contract, and `Given T` reads the installed `T`.
    let result ← `(Omegyu.Operand.expr result $V)
    let given := info.within (`Fold ++ `Given)
    cmds := cmds.push (← `(command|
      abbrev $given $expl* $opens* ($ι : Omegyu.Operand) (result : Omegyu.Operand)
          (params : List Omegyu.Operand := []) : Type 1 :=
        {$V : Omegyu.Ty → Type} →
          Omegyu.Operand.arrows $V $(armsOf result result) params))
    cmds := cmds.push (← `(command|
      abbrev $(info.within `Fold) $expl* $opens* (result : Omegyu.Operand)
          (params : List Omegyu.Operand := []) : Type 1 :=
        {$ι : Omegyu.Operand} →
          $(apply given (info.args ++ #[(ι : Term), ← `(result), ← `(params)]))))
  if nested then
    let view := apply (info.within `View) (info.args ++ #[(V : Term), (ι : Term), C])
    cmds := cmds ++ #[
      ← `(command| structure $(info.within `View) $expl* $opens* ($V : Omegyu.Ty → Type)
          ($ι : Omegyu.Operand) ($C : Type) where
        bound : Omegyu.Box.Scope $V $ι
        label : Omegyu.Expr $V $τ
        resolve : Omegyu.Expr $V .u256 → Omegyu.Code $V $ι $C),
      ← `(command| def $(info.within `openItem) $impl* $opens*
          {$V : Omegyu.Ty → Type} {$ι : Omegyu.Operand} {$C : Type}
          ($limit : Omegyu.Box.Scope $V $ι)
          ($x : Omegyu.Expr $V $τ) ($get : Omegyu.Expr $V .u256 → Omegyu.Code $V $ι $C) :
          Omegyu.Code $V $ι $view := pure ⟨$limit, $x, $get⟩),
      ← `(command| def $(info.within (`View ++ `cases)) $impl* $opens*
          {$V : Omegyu.Ty → Type} {$ι : Omegyu.Operand} {$C $R : Type} [Omegyu.Joins $V $R]
          ($x : $view) ($a : $(armsOf C R)) : Omegyu.Code $V $ι $R :=
        $unpack $a ($x).bound ($x).label ($x).resolve),
      ← `(command| def $(info.within `Build) $expl* $opens* ($V : Omegyu.Ty → Type) : Type :=
        Omegyu.Box.Layer (Omegyu.Expr $V $τ) (Omegyu.Box.Builder $V $root)),
      ← `(command| def $(info.within `buildLayer) $impl* $opens* {$V : Omegyu.Ty → Type}
          (b : $(apply (info.within `Build) (info.args.push V))) :
          Omegyu.Box.Layer (Omegyu.Expr $V $τ) (Omegyu.Box.Builder $V $root) := b)]
  for c in info.ctors do
    let short := Name.mkSimple c.name.getString!
    let owner := if nested then info.name else g.vertices[c.owner]!.name
    let build := apply (global (owner ++ `Build)) (info.args.push V)
    let xs := (Array.range c.fields.size).map (nth "field")
    let binders ← c.fields.mapIdxM fun i f => do
      let t ← match f.position with
        | .payload => f.codeType V
        | .nested id => pure (apply (global (id ++ `Build)) (info.args.push V))
      `(bracketedBinder| ($(xs[i]!) : $t))
    let mut inject : Term := info.within (`Node ++ `Expr ++ info.label c)
    for (id, _) in info.params do inject ← `($inject ($id:ident := $id))
    let emit ← layer inject c.fields xs true
    let out ← if nested then pure emit else `(⟨Omegyu.Box.Plan.algebra $emit⟩)
    cmds := cmds.push (← `(command| def $(global (owner ++ `Build ++ short)) $impl* $opens*
        {$V : Omegyu.Ty → Type} $binders* : $build := $out))
  return cmds

private def fieldCode (g : Info) (p : Fragment) : MacroM (Array Command) := do
  let info : Info := { g with name := p.name }
  let impl ← g.implicits
  let expl ← g.explicits
  let opens ← g.values
  let V := mkIdent `V
  let ι := unusedOperand g
  let C := mkIdent `Child
  let s := mkIdent `scope
  let x := mkIdent `x
  let a := mkIdent `arg
  let get := mkIdent `get
  let root ← `(Omegyu.Ty.of $(apply (g.within `Node) g.args))
  let τ ← `(Omegyu.Ty.of $(apply (info.within `Node) info.args))
  let build := fun name => apply (global (name ++ `Build)) (g.args.push V)
  let view := fun name =>
    apply (global (name ++ `View)) (g.args ++ #[(V : Term), (ι : Term), C])
  let collection := fun (arr : Bool) (t : Term) => if arr then `(Array $t) else `(List $t)
  let toList := fun (arr : Bool) => if arr then `(Array.toList $a) else pure (a : Term)
  let (fmt, builder, make, value, expose, test) ← match p.shape with
    | .edge i => do
      let check ← `(Omegyu.Box.Scope.edge $s $(quote i) $x)
      -- A cursor and a fold both resolve an index against their own
      -- prefix. Only a choice of target sorts needs a second observation.
      let expose ← if g.vertices.size == 1 then `($get $x)
        else `(Bind.bind $check (fun _ => $get $x))
      pure (← `(Omegyu.Std.Packing.Measured.child), build g.vertices[i]!.name,
        ← `(Omegyu.Box.Layer.relabel (fun j => Omegyu.Expr.const (τ := .u256) j)
          (Omegyu.Box.Layer.one (Omegyu.Box.TypedBuilder.plan $a))), (C : Term),
        expose, check)
    | .group i arr => do
      let b ← collection arr (build g.vertices[i]!.name)
      let make ← `(Omegyu.Box.Layer.bounds (List.map Omegyu.Box.TypedBuilder.plan $(← toList arr)))
      let expose ← `(Omegyu.Box.Scope.group $s $(quote i) $x $get)
      let test ← `(Bind.bind (Omegyu.Box.Scope.group $s $(quote i) $x (fun _ => pure ()))
        (fun _ => pure ()))
      pure (← `(Omegyu.Std.Packing.Measured.children), b, make,
        ← `(Omegyu.Box.Children $V $ι $C), expose, test)
    | .series arr id => do
      let fmt ← `(Omegyu.Std.Packing.Measured.array $(← g.specialize (id ++ `nodeFormat)))
      let b ← collection arr (build id)
      let make ← `(Omegyu.Box.Layer.repeated $(← g.specialize (id ++ `buildLayer)) $(← toList arr))
      let test ← `(Omegyu.Box.Children.validate $x ($(← g.specialize (id ++ `checkNode)) $s))
      let getItem ← `(fun v => $(← g.specialize (id ++ `openItem)) $s v $get)
      pure (fmt, b, make, ← `(Omegyu.Box.Children $V $ι $(view id)),
        ← `(pure (Omegyu.Box.Children.labels $x $getItem)), test)
    | .constructors cs => return ← boxedCode g { info with ctors := cs } true
  return #[
    ← `(command| def $(info.within `nodeFormat) $impl* $opens* :
        Omegyu.Std.Packing.Measured $τ := $fmt),
    ← `(command| abbrev $(info.within `Build) $expl* $opens* ($V : Omegyu.Ty → Type) :=
      $builder),
    ← `(command| def $(info.within `buildLayer) $impl* $opens* {$V : Omegyu.Ty → Type}
        ($a : $(build p.name)) : Omegyu.Box.Layer (Omegyu.Expr $V $τ) (Omegyu.Box.Builder $V $root) :=
      $make),
    ← `(command| abbrev $(info.within `View) $expl* $opens* ($V : Omegyu.Ty → Type)
        ($ι : Omegyu.Operand) ($C : Type) :=
      $value),
    ← `(command| def $(info.within `openItem) $impl* $opens* {$V : Omegyu.Ty → Type}
        {$ι : Omegyu.Operand} {$C : Type}
        ($s : Omegyu.Box.Scope $V $ι) ($x : Omegyu.Expr $V $τ)
        ($get : Omegyu.Expr $V .u256 → Omegyu.Code $V $ι $C) :
        Omegyu.Code $V $ι $(view p.name) := $expose),
    ← `(command| def $(info.within `checkNode) $impl* $opens* {$V : Omegyu.Ty → Type}
        {$ι : Omegyu.Operand}
        ($s : Omegyu.Box.Scope $V $ι) ($x : Omegyu.Expr $V $τ) :
        Omegyu.Code $V $ι Unit := $test)]

/-- Constructor membership is a compile-time choice over the flat sum.
A one-sort family needs no tag test on its edges. -/
private def classifier (g : Info) (τ : Term) : MacroM (Array Command) := do
  let V := mkIdent `V
  let impl ← g.implicits
  let opens ← g.values
  let decl := g.within `classifier
  if g.vertices.size == 1 then
    return #[← `(command| def $decl $impl* $opens* {$V : Omegyu.Ty → Type} :
      Omegyu.Box.Classifier $V $τ := none)]
  let host := hostType g
  let kind := g.within `kind
  let project := g.within `project
  let law := g.within `owner_project
  let mut tags : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for i in [:g.vertices.size] do
    tags := tags.push (← `(Parser.Term.matchAltExpr| | $(injection g i):ident _ => $(quote i)))
  let mut owners ← `(Omegyu.Box.Owners.nil)
  for c in g.ctors.reverse do
    owners ← `(Omegyu.Box.Owners.cons $(quote c.owner) $owners)
  let label ← `(fun (x : $host) (base : Nat) =>
    Omegyu.toVal (τ := $τ) (Omegyu.Box.Layer.label ($project x) base))
  return #[
    ← `(command| def $kind $impl* (x : $host) : Nat := match x with $tags:matchAlt*),
    ← `(command| theorem $law $impl* $opens* (x : $host) (base : Nat) :
        Omegyu.Box.Owners.ownerOf $owners ($label x base) =
          some ($kind x) := by
      cases x <;> rename_i a <;> cases a <;> rfl),
    ← `(command| def $decl $impl* $opens* {$V : Omegyu.Ty → Type} :
        Omegyu.Box.Classifier $V $τ :=
      Omegyu.Box.Owners.certified $owners $kind $label $law)]

private def rootCode (g : Info) (v : Vertex) (i : Nat) : MacroM (Array Command) := do
  let info : Info := { g with name := v.name }
  let impl ← g.implicits
  let expl ← g.explicits
  let opens ← g.values
  let T := v.input
  let node := apply (g.within `Node) g.args
  let τ ← `(Omegyu.Ty.of $node)
  let format ← g.specialize (g.name ++ `nodeFormat)
  let codec ← `(Omegyu.Std.Packing.Measured.indexed $format)
  let σ ← `(Omegyu.Std.Packing.Indexed.storage $codec)
  let test ← g.specialize (g.name ++ `classifier)
  let V := mkIdent `V
  let ι := unusedOperand g
  let R := mkIdent `Result
  let α := mkIdent `resultType
  let p := mkIdent `pos
  let s := mkIdent `source
  let x := mkIdent `value
  let a := mkIdent `arms
  let ofV := fun name => apply (info.within name) (info.args.push V)
  let armsOf := fun (c r : Term) =>
    apply (g.within `Arms) (info.args ++ #[(V : Term), (ι : Term), c, r])
  let cursor := apply (info.within `Cursor) (info.args ++ #[(V : Term), (ι : Term)])
  let code := ofV `Expr
  let stored := ofV `At
  let unpack ← g.specialize (g.name ++ `unpack)
  let cases := info.within (`Cursor ++ `cases)
  let fold := info.within `foldNodes
  let validate ← g.specialize (g.name ++ `checkNode)
  let result ← `(Omegyu.Expr $V $α)
  let body := mkIdent `body
  let init := mkIdent `initial
  let q := mkIdent `cursor
  let build := ofV `Build
  let mut cmds := #[
      ← `(command| abbrev $(info.within `Expr) $expl* $opens* ($V : Omegyu.Ty → Type) : Type :=
        Omegyu.Expr $V (Omegyu.Ty.array $τ)),
      ← info.asExpr T code V,
      ← `(command| def $(info.within `At) $expl* $opens* ($V : Omegyu.Ty → Type) : Type :=
        Omegyu.Ref $V (.list $σ)),
      ← `(command| def $(info.within `Cursor) $expl* $opens* ($V : Omegyu.Ty → Type)
          ($ι : Omegyu.Operand) : Type :=
        Omegyu.Box.Cursor $V $ι $τ),
      ← `(command| instance $(info.within `instStorable):ident $impl* $opens* :
          Omegyu.Storable $T (.list $σ) $(apply (info.within `At) info.args) :=
        ⟨{ ofShape := fun v => Omegyu.ofVal (Omegyu.Std.Packing.Indexed.decode $codec v)
           store := fun r => r
           info := Omegyu.Std.Packing.Indexed.info $codec }⟩),
      ← `(command| def $cases $impl* $opens* {$V : Omegyu.Ty → Type} {$ι : Omegyu.Operand}
          {$R : Type}
          [Omegyu.Joins $V $R] ($q : $cursor) ($a : $(armsOf cursor R)) :
          Omegyu.Code $V $ι $R := do
        let $p : Omegyu.Box.Cursor $V $ι $τ := $q
        ($unpack $a (Omegyu.Box.Source.scope (Omegyu.Box.Cursor.source $p) $test
          (Omegyu.Box.Cursor.index $p)) (← Omegyu.Box.Source.read (Omegyu.Box.Cursor.source $p)
          (Omegyu.Box.Cursor.index $p)) (Omegyu.Box.Cursor.child $p))),
      ← `(command| def $fold $impl* $opens* {$V : Omegyu.Ty → Type} {$ι : Omegyu.Operand}
          {$α : Omegyu.Ty}
          ($s : Omegyu.Box.Source $V $ι $τ) ($a : $(armsOf result result)) :
          Omegyu.Code $V $ι $result :=
        Omegyu.Box.Source.fold $s (fun j => $unpack $a (Omegyu.Box.Source.scope $s $test j))),
      ← `(command| def $(info.within (`At ++ `set)) $impl* $opens* {$V : Omegyu.Ty → Type}
          {$ι : Omegyu.Operand}
          ($s : $stored) ($x : $code) : Omegyu.Code $V $ι Unit :=
        Omegyu.Box.install $format $s $x $test $(quote i) $validate)]
  if info.params.isEmpty then
    cmds := cmds.push (← `(command| instance $(info.within `instNamed):ident :
      Omegyu.Named $T := ⟨$(quote (toString info.name))⟩))
  cmds := cmds ++ #[
    ← `(command| def $(info.within (`Expr ++ `make)) $impl* $opens* {$V : Omegyu.Ty → Type}
        ($x : $build) : $code := Omegyu.Box.build (Omegyu.Box.TypedBuilder.plan $x)),
    ← `(command| def $(info.within (`At ++ `build)) $impl* $opens* {$V : Omegyu.Ty → Type}
        {$ι : Omegyu.Operand}
        ($s : $stored) ($x : $build) : Omegyu.Code $V $ι Unit :=
      $(info.within (`At ++ `set)) $s (Omegyu.Box.build (Omegyu.Box.TypedBuilder.plan $x)))]
  for (name, receiver) in [(`Expr, code), (`At, stored)] do
    let src ← if name == `Expr then `(pure (Omegyu.Box.memory $x)) else `(Omegyu.Box.stored $format $x)
    let access := info.within (name ++ `nodes)
    cmds := cmds ++ #[
      ← `(command| def $access $impl* $opens* {$V : Omegyu.Ty → Type} {$ι : Omegyu.Operand}
          ($x : $receiver) :
          Omegyu.Code $V $ι (Omegyu.Box.Source $V $ι $τ) := do
        Omegyu.Box.Source.expect (← ($src)) $test $(quote i)),
      ← `(command| def $(info.within (name ++ `cases)) $impl* $opens* {$V : Omegyu.Ty → Type}
          {$ι : Omegyu.Operand}
          {$R : Type} [Omegyu.Joins $V $R] ($x : $receiver) ($a : $(armsOf cursor R)) :
          Omegyu.Code $V $ι $R := do
        ($cases (← Omegyu.Box.Source.root (← ($access $x))) $a)),
      ← `(command| def $(info.within (name ++ `fold)) $impl* $opens* {$V : Omegyu.Ty → Type}
          {$ι : Omegyu.Operand}
          {$R : Type} ($x : $receiver) ($a : $(armsOf R R)) {$α : Omegyu.Ty}
          [w : Omegyu.Expression $V $R $α] : Omegyu.Code $V $ι $R :=
        match w.exact with
        | .same => do ($fold (← ($access $x)) $a)),
      ← `(command| def $(info.within (name ++ `walk)) $impl* $opens* {$V : Omegyu.Ty → Type}
          {$ι : Omegyu.Operand}
          {$R : Type} ($x : $receiver) ($init : $R)
          ($body : $R → $cursor → Omegyu.Code $V $ι $R) {$α : Omegyu.Ty}
          [Omegyu.Expression $V $R $α] : Omegyu.Code $V $ι $R := do
        Omegyu.Box.Source.walk (← ($access $x)) $init $body)]
  return cmds

/-- Recursive fields can introduce their own constructor families. Resolve
overlapping constructor names with the same labels as the generated arms. -/
private def armLinks (info : Info) : Array Link :=
  info.ctors.flatMap fun c =>
    let label := info.label c
    #[link (info.name ++ `Arms ++ label) c.name,
      link (info.name ++ `Node ++ label) c.name,
      link (info.name ++ `Node ++ `Expr ++ label) c.name]

/-- All nodes in the arena are values, including the payloads introduced
by a nested layer. Storage handles have no snapshot representation. -/
def deriveBox (info : Info) : CommandElabM Unit := do
  let name := info.name
  if (← getEnv).contains (name ++ `instStorable) && (← getEnv).contains (name ++ `instValue) then
    return
  let cmds ← liftTermElabM do
    let nested := info.nested.flatMap fun f => match f.shape with
      | .constructors cs => cs
      | _ => #[]
    for c in info.ctors ++ nested do
      for f in c.fields do
        if f.position != .payload then continue
        if f.type.isForall then
          throwError "deriving Value: the field `{f.name}` of `{c.name}` is a mapping. \
            A recursive node needs a value that can be copied"
        ensure "deriving Value" c.name f ``Value [mkConst ``Ty]
          m!"which needs a `Value` instance to be copied into a recursive node"
    liftMacroM do
      let mut cmds ← hostCommands info
      for part in info.nested do cmds := cmds.push (← partNode info part)
      cmds := cmds.push (← nodeType info)
      let τ ← `(Omegyu.Ty.of $(apply (info.within `Node) info.args))
      let expl ← info.explicits
      let opens ← info.values
      for v in info.vertices do
        cmds := cmds.push (← `(command| def $(global (v.name ++ `Build)) $expl* $opens*
            (V : Omegyu.Ty → Type) : Type :=
          Omegyu.Box.TypedBuilder V $τ $(v.input)))
      for part in info.nested do
        cmds := cmds ++ (← fieldFamily info part) ++ (← fieldCode info part)
      cmds := cmds ++ (← boxedValue info info none) ++ (← blanks info)
      cmds := cmds ++ (← classifier info τ)
      cmds := cmds ++ (← boxedCode info info false)
      for v in info.vertices, i in [:info.vertices.size] do
        if v.exported then cmds := cmds ++ (← rootValue info v i) ++ (← rootCode info v i)
      return cmds
  let links := info.vertices.flatMap fun v =>
    let publicLinks := if v.exported then
        #[link (v.name ++ `instValue) v.name, link (v.name ++ `instStorable) v.name,
          link (v.name ++ `Expr) v.name, link (v.name ++ `At) v.name]
      else #[]
    publicLinks ++ v.ctors.map fun c => link (v.name ++ `Build ++ .mkSimple c.name.getString!) c.name
  let inner := info.nested.flatMap fun p =>
    match p.shape with
    | .constructors cs => armLinks { info with name := p.name, ctors := cs }
    | _ => #[]
  let family := #[link (name ++ `Arms) name, link (name ++ `Fold) name,
    link (name ++ `Fold ++ `Given) name, link (name ++ `Node) name]
  elabLinked (links ++ family ++ armLinks info ++ inner) cmds

end Omegyu.Deriving
