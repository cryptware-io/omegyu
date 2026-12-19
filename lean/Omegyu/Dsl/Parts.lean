import Omegyu.Dsl.Code
import Omegyu.Lang.Derive

/-!
# Contracts of several parts

A part is a module with the constructor that installs what its methods
read (`Part`, made by `Module.behind`). Parts compose side by side:

```
def escrow : Part [Address, Address] Terms := Escrow.impl.module.behind Escrow.setup
def fees : Part [U256] Fees := Fees.impl.module.behind Fees.setup

def contract : Contract := (escrow ++ fees).deployed "Both"
```

The contract's constructor takes the arguments of both parts in order and
runs each constructor. It installs one value, which holds what each
returned, and each module reads its own. `++` owns the pairing and both
projections, so no value is threaded by hand or read by the wrong module.
A part that installs nothing adds nothing to the value. `Part.on` takes a
part's arguments from others, as when two parts share one.

Parts that share a value, or code that reads several at once, name the
installed value themselves. Each module is put within it by the function
that finds or builds its own, so a shared field is stored once:

```
structure Installed where
  token : Address
  seller : Address
  rate : U256
  deriving Value

def contract : Contract :=
  (escrow.module.within Installed (fun i => .mk i.token i.seller) ++
    fees.module.within Installed (fun i => .mk i.rate i.seller))
    |>.deployed "Both" setup
```

A read copies the installed value whole from the code, which was measured
at about 6 gas for each word. The laws are in `Omegyu/Logic/Parts.lean`.
-/

namespace Omegyu

variable {ι κ : Operand}

/-! ## A value within what a contract installs -/

/-- How code finds a value of `ι` in one of `κ`, such as the terms in a
record that holds them. -/
structure Operand.Field (κ ι : Operand) where
  /-- The value found, between the types of the language. -/
  wire : {V : Ty → Type} → Expr V κ.ty → Expr V ι.ty

namespace Operand.Field

/-- What a function finds or builds, such as `fun installed =>
installed.terms`. Both of its types are the names their authors wrote, so
the binder needs no annotation and has its fields. -/
def of {K I : (Ty → Type) → Type} [whole : κ.Named K] [mine : ι.Named I]
    (select : {V : Ty → Type} → K V → I V) : κ.Field ι where
  wire {V} x :=
    mine.named (fun α => α → Expr V ι.ty) id (select (whole.named (fun α => α) x))

/-- Where code finds the value in a contract that installs `κ`: the
installed value, then what the field finds in it. -/
def read (field : κ.Field ι) {V : Ty → Type} : Stmt V κ ι.ty :=
  .bind .immutable fun v => .ret (field.wire (.var v))

/-- Finding a value writes nothing, so a view stays one. -/
theorem read_readOnly (field : κ.Field ι) : Stmt.ReadOnly (field.read (V := Ty.denote)) :=
  .bind .immutable fun _ => .ret _

end Operand.Field

/-- The method where its contract installs `κ`: where its code read its
own installed value, it reads what `field` finds in the contract's. -/
def Method.reading (m : Method ι) (field : κ.Field ι) : Method κ :=
  m.given field.read field.read_readOnly

/-- The receiver where its contract installs `κ`. -/
def Receiver.reading (r : Receiver ι) (field : κ.Field ι) : Receiver κ :=
  r.given field.read

/-- The module where its contract installs `κ`: each method reads what
`field` finds in the contract's installed value. Every method keeps its
signature, so the module implements the interfaces it was built for. -/
def Module.reading (m : Module ι) (field : κ.Field ι) : Module κ :=
  { methods := m.methods.map (·.reading field), interfaces := m.interfaces }

/-- The method in a contract that installs `κ`: where its code read its
own installed value, it reads what `select` gives of the contract's. -/
def Method.within (m : Method ι) (κ : Operand) {K I : (Ty → Type) → Type}
    [κ.Named K] [ι.Named I] (select : {V : Ty → Type} → K V → I V) : Method κ :=
  m.reading (.of select)

/-- The receiver in a contract that installs `κ`. -/
def Receiver.within (r : Receiver ι) (κ : Operand) {K I : (Ty → Type) → Type}
    [κ.Named K] [ι.Named I] (select : {V : Ty → Type} → K V → I V) : Receiver κ :=
  r.reading (.of select)

/-- The module in a contract that installs `κ`: where its code read its
own installed value, it reads what `select` gives of the contract's.
`escrow.module.within Installed (·.terms)` is the escrow's module in a
contract whose constructor returns an `Installed`, which holds the terms. -/
def Module.within (m : Module ι) (κ : Operand) {K I : (Ty → Type) → Type}
    [κ.Named K] [ι.Named I] (select : {V : Ty → Type} → K V → I V) : Module κ :=
  m.reading (.of select)

/-! ## Parts side by side -/

/-- Two values side by side: what a contract of two parts installs. -/
abbrev Operand.pair (ι κ : Operand) : Operand :=
  ⟨.tuple [ι.ty, κ.ty], fun V => Expr V (.tuple [ι.ty, κ.ty]), .same, ι.host × κ.host,
    @Value.pair _ _ _ _ ι.value κ.value⟩

/-- The first of two values side by side. -/
def Operand.Field.first : (ι.pair κ).Field ι := ⟨fun x => .get .here x⟩

/-- The second of two values side by side. -/
def Operand.Field.second : (ι.pair κ).Field κ := ⟨fun x => .get (.there .here) x⟩

/-- What a contract of two parts installs, given what each does. A part
that installs nothing adds nothing, and its module goes where the other's
value is installed. -/
class Operand.Beside (ι κ : Operand) (both : outParam Operand) where
  /-- The code of both constructors, in order, and the value of both. -/
  join : {μ : Operand} → {V : Ty → Type} → Stmt V μ ι.ty → Stmt V μ κ.ty → Stmt V μ both.ty
  /-- The first part's module where the value of both is installed. -/
  first : Module ι → Module both
  /-- The second part's module where the value of both is installed. -/
  second : Module κ → Module both

namespace Operand.Beside

-- A part installs nothing when its value is the empty tuple, under any name.
variable {E : (Ty → Type) → Type} {valid : Expr.Alias (fun V => Expr V (.tuple [] [])) E}
  {host : Type} {value : Value host (.tuple [] [])}

instance none :
    Operand.Beside ⟨.tuple [] [], E, valid, host, value⟩ ⟨.tuple [] [], E, valid, host, value⟩
      ⟨.tuple [] [], E, valid, host, value⟩ where
  join first second := .bind first fun _ => second
  first m := m
  second m := m

instance (priority := mid) right : Operand.Beside ⟨.tuple [] [], E, valid, host, value⟩ κ κ where
  join first second := .bind first fun _ => second
  first m := m.given (.ret (.const ())) (.ret _)
  second m := m

instance (priority := mid) left : Operand.Beside ι ⟨.tuple [] [], E, valid, host, value⟩ ι where
  join first second := .bind first fun x => .bind second fun _ => .ret (.var x)
  first m := m
  second m := m.given (.ret (.const ())) (.ret _)

instance (priority := low) pair : Operand.Beside ι κ (ι.pair κ) where
  join first second :=
    .bind first fun x => .bind second fun y => .ret (.cons (.var x) (.cons (.var y) (.const ())))
  first m := m.reading .first
  second m := m.reading .second

end Operand.Beside

namespace Part

variable {V : Ty → Type} {μ : Operand} {as bs out : List Operand}

/-- A function of the parameters of one, then those of another. The first
has all its arguments before the other takes any, and its statement decides
the other. -/
def chain {α β : Ty} :
    {as : List Operand} → Fn V μ (as.map Operand.ty) α →
      (Stmt V μ α → Fn V μ (bs.map Operand.ty) β) → Fn V μ ((as ++ bs).map Operand.ty) β
  | [], body, next => next body
  | _ :: _, body, next => fun x => chain (body x) next

/-- The values of two argument lists as those of one. -/
def args : {as : List Operand} → Values (as.map Operand.ty) → Values (bs.map Operand.ty) →
    Values ((as ++ bs).map Operand.ty)
  | [], _, ys => ys
  | _ :: _, (x, xs), ys => (x, args xs ys)

theorem apply_chain {α β : Ty} :
    {as : List Operand} → (body : Fn Ty.denote μ (as.map Operand.ty) α) →
    (next : Stmt Ty.denote μ α → Fn Ty.denote μ (bs.map Operand.ty) β) →
    (xs : Values (as.map Operand.ty)) → (ys : Values (bs.map Operand.ty)) →
      Fn.apply (chain body next) (args xs ys) = Fn.apply (next (Fn.apply body xs)) ys
  | [], _, _, _, _ => rfl
  | _ :: _, body, next, (x, xs), ys => apply_chain (body x) next xs ys

/-- The parameters of two parts as those of one, written out:
`[Address, Address]` beside `[U256]` are `[Address, Address, U256]`. It
carries the function of those parameters and what makes it one: it takes
the first's arguments, then the other's. -/
class Chain (as bs : List Operand) (out : outParam (List Operand)) where
  /-- A function of the parameters of one, then those of another. -/
  chain : {V : Ty → Type} → {μ : Operand} → {α β : Ty} → Fn V μ (as.map Operand.ty) α →
    (Stmt V μ α → Fn V μ (bs.map Operand.ty) β) → Fn V μ (out.map Operand.ty) β
  /-- The values of both argument lists as those of one. -/
  args : Values (as.map Operand.ty) → Values (bs.map Operand.ty) → Values (out.map Operand.ty)
  apply : ∀ {μ : Operand} {α β : Ty} (body : Fn Ty.denote μ (as.map Operand.ty) α)
    (next : Stmt Ty.denote μ α → Fn Ty.denote μ (bs.map Operand.ty) β)
    (xs : Values (as.map Operand.ty)) (ys : Values (bs.map Operand.ty)),
    Fn.apply (chain body next) (args xs ys) = Fn.apply (next (Fn.apply body xs)) ys

instance Chain.nil : Chain [] bs bs where
  chain body next := next body
  args _ ys := ys
  apply _ _ _ _ := rfl

instance Chain.cons {a : Operand} [rest : Chain as bs out] : Chain (a :: as) bs (a :: out) where
  chain body next := fun x => rest.chain (body x) next
  args xs ys := (xs.1, rest.args xs.2 ys)
  apply body next xs ys := rest.apply (body xs.1) next xs.2 ys

/-- Lists that are not written out keep the append. -/
instance (priority := low) Chain.any : Chain as bs (as ++ bs) where
  chain := Part.chain
  args := Part.args
  apply := apply_chain

/-- Two parts side by side. The constructor takes the arguments of the
first, then those of the second, and runs their constructors in that order.
Each module reads what its own constructor returned. The cells and the
reserved storage are those of both. -/
def append {both : Operand} [side : Operand.Beside ι κ both] [params : Chain as bs out]
    (a : Part as ι) (b : Part bs κ) : Part out both where
  setup := params.chain a.setup fun first => Fn.map (side.join first) b.setup
  module := side.first a.module ++ side.second b.module
  cells := a.cells ++ b.cells
  claims := a.claims ++ b.claims

instance {both : Operand} [Operand.Beside ι κ both] [Chain as bs out] :
    HAppend (Part as ι) (Part bs κ) (Part out both) :=
  ⟨append⟩

end Part

/-! ## Arguments from others -/

/-- Some arguments together, written out: nothing, one expression, or a
tuple of them, each under the name its author wrote. -/
class Operand.Inputs (ps : List Operand) (T : outParam ((Ty → Type) → Type)) where
  /-- The arguments in order. -/
  args : {V : Ty → Type} → T V → Args V (ps.map Operand.ty)

instance Operand.Inputs.nil : Operand.Inputs [] (fun _ => Unit) := ⟨fun _ => ()⟩

instance Operand.Inputs.one {τ : Ty} {E : (Ty → Type) → Type} {valid host value} :
    Operand.Inputs [⟨τ, E, valid, host, value⟩] E where
  args x :=
    match valid, x with
    | .same, x => (x, ())

instance Operand.Inputs.cons {τ : Ty} {E : (Ty → Type) → Type} {valid host value}
    {q : Operand} {qs : List Operand} {T : (Ty → Type) → Type}
    [rest : Operand.Inputs (q :: qs) T] :
    Operand.Inputs (⟨τ, E, valid, host, value⟩ :: q :: qs) (fun V => E V × T V) where
  args x :=
    match valid, x with
    | .same, (x, xs) => (x, rest.args xs)

/-- The part with its constructor's arguments taken from others. `route`
gives them as a function of the new ones, so two parts can share one:
`(token ++ owned).on [Address, U256] fun admin supply => (admin, supply, admin)`. -/
def Part.on {ps : List Operand} (p : Part ps ι) (qs : List Operand)
    {T F : (Ty → Type) → Type} [inputs : Operand.Inputs ps T] [arrows : Operand.Arrows qs T F]
    (route : {V : Ty → Type} → F V) : Part qs ι where
  setup := arrows.fn (fun given => Fn.invoke p.setup (inputs.args given)) route
  module := p.module
  cells := p.cells
  claims := p.claims

/-! ## A contract as a part -/

/-- A function of a wire signature as one of the operands of its types. -/
def Fn.operands {V : Ty → Type} {ρ : Ty} :
    {ts : List Ty} → Fn V ι ts ρ → Fn V ι ((ts.map Operand.of).map Operand.ty) ρ
  | [], body => body
  | _ :: _, body => fun x => operands (body x)

/-- The values of the operands of a wire signature as values of it. -/
def Values.wire : {ts : List Ty} → Values ((ts.map Operand.of).map Operand.ty) → Values ts
  | [], _ => ()
  | _ :: _, (x, xs) => (x, wire xs)

/-- The contract as a part: its constructor, and its methods under the
policies it has. A contract that deploys directly goes behind proxies this
way, `contract.part.kept "name" |>.proxied "Impl"`, and composes with other
parts. The layout, the receiver and the pinned declarations are choices of
a deployment, which the part leaves open. -/
def Contract.part (C : Contract) : Part (C.ctorParams.map Operand.of) C.immutables where
  setup := Fn.operands (Fn.map (fun st => st.given (.ret (.const ()))) C.ctor)
  module := { methods := C.methods, interfaces := C.interfaces }

end Omegyu
