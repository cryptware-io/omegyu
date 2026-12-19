import Omegyu.Lang.Code
import Omegyu.Lang.Derive
import Omegyu.Lang.Policy
import Omegyu.Lang.Storable

/-!
# Writing statements with `do`

`Code V α` is a statement under construction that hands a Lean value `α` to
what follows it.  It is a monad, so contract logic is written in Lean's `do`
notation: `let x ← …` runs a statement and names its value, and everything
else in the block is ordinary Lean, evaluated when the contract is built.
With `open Omegyu.Dsl`, an `if` on a Lean
condition selects code at build time. An `if` on a contract value
branches when the contract runs.
-/

namespace Omegyu

namespace Expr

/-- The tuple of `n` values of one type, from a list of them. -/
def replicated : (xs : List (Expr V τ)) → Expr V (.tuple (List.replicate xs.length τ))
  | [] => .const ()
  | x :: xs => .cons x (replicated xs)

/-- A fixed array of the given values, which costs no more than the
values: `Expr.vector [x, y, z]`. -/
def vector (xs : List (Expr V τ)) (p : 0 < xs.length := by exact Nat.zero_lt_succ _) :
    Expr V (.vector τ xs.length p) :=
  .un (.ofTuple rfl) (replicated xs)

/-- A dynamic array with a known number of expressions, including zero. -/
def ofList : List (Expr V τ) → Expr V (.array τ)
  | [] => .const []
  | x :: xs => .un .toArray (vector (x :: xs))

end Expr

variable {V : Ty → Type} {ι : Operand}

/-- Reverts with an error; nothing follows. -/
def revertWith (e : ErrorDecl) (args : Args V e.params) : Code V ι α :=
  fun _ _ => .revert e args

/-- Fails with Solidity's `Panic` of a code; nothing follows. -/
def panicWith (code : Nat) : Code V ι α :=
  fun _ _ => .panic code

/-- Goes on when the condition holds and runs `otherwise` when it does not:
code with no value to go on with, such as a revert or a panic. -/
def requireElse (c : Expr V .bool) (otherwise : Code V ι Empty) : Code V ι Unit :=
  fun ρ k => .ite c (k ()) (otherwise ρ nofun)

/-- Emits an event. -/
def emitEvent (e : EventDecl) (args : Args V e.params) : Code V ι Unit := .exec (.emit e args)

/-- Infer the wire index of an expression while preserving its name. -/
class Expression (V : Ty → Type) (E : Type) (τ : outParam Ty) where
  exact : Expr.Alias (Expr V τ) E

-- A discarded loop can leave the invocation parameter of its seed open.
-- The loop count fixes that parameter even when the body ignores the seed.
@[default_instance] instance : Expression V (Expr V τ) τ := ⟨.same⟩

/-- Both paths produce the same type, including its field projections. -/
def branch (c : Expr V .bool) (t e : Code V ι α) {τ} [a : Expression V α τ] : Code V ι α :=
  match a.exact with
  | .same => .stmt (.ite c t.toStmt e.toStmt)

/-- Solidity's panic for a value no member of an enum has: what the case
analysis of a sum fails with on a tag no alternative has. -/
def invalidTag : Nat := 0x21

/-- Code for each alternative of a sum, in order, run at the alternative's
place. -/
def Branches (V : Ty → Type) (ι : Operand) (τ : Ty) : List Shape → Type
  | [] => Unit
  | a :: as => (Ref V a → Code V ι (Expr V τ)) × Branches V ι τ as

/-- The code for an alternative. -/
def Branches.get : {alts : List Shape} → Branches V ι τ alts → Shape.Alt alts a → Ref V a →
    Code V ι (Expr V τ)
  | _ :: _, (f, _), .here => f
  | _ :: _, (_, fs), .there m => fs.get m

/-- Runs the code for the alternative, from index `i` on among `rest`,
whose index the tag is; fails with `invalidTag` past the last. -/
def Branches.dispatch (tag : Expr V .u256) : (i : Nat) → (rest : List Shape) →
    (∀ {a : Shape}, Shape.Alt rest a → Ref V a) → Branches V ι τ rest → Stmt V ι τ
  | _, [], _, () => .panic invalidTag
  | i, _ :: _, place, (f, fs) =>
    .ite (.bin .eq tag (.const (BitVec.ofNat 256 i))) (f (place .here)).toStmt
      (dispatch tag (i + 1) _ (fun m => place (.there m)) fs)

/-- Runs the code for the alternative a sum holds at its place, and names
what it computes: one read of the tag, then one comparison for each
alternative up to the one held.  Fails with `invalidTag` when the tag is no
alternative's index. -/
def Ref.cases (u : Ref V (.sum alts)) (branches : Branches V ι τ alts) :
    Code V ι (Expr V τ) := do
  let tag ← u.tag.load
  .stmt (branches.dispatch tag 0 alts fun m => u.alt m)

/-- Makes a sum hold an alternative, as the alternative last held it, and
gives its place. -/
def Ref.select (u : Ref V (.sum alts)) (m : Shape.Alt alts a) : Code V ι (Ref V a) := do
  u.tag.set (.const (BitVec.ofNat 256 m.index))
  return u.alt m

/-- Code for each alternative of a sum of values, in order, given the value
the alternative holds. -/
def Arms (V : Ty → Type) (ι : Operand) (ρ : Ty) : List Ty → Type
  | [] => Unit
  | a :: as => (Expr V a → Code V ι (Expr V ρ)) × Arms V ι ρ as

/-- The code for an alternative. -/
def Arms.get : {τs : List Ty} → Arms V ι ρ τs → Member τs τ → Expr V τ → Code V ι (Expr V ρ)
  | _ :: _, (f, _), .here => f
  | _ :: _, (_, fs), .there m => fs.get m

/-- Runs the code for an alternative of the sum `x`, given what it holds. -/
def Arms.run (x : Expr V (.sum τs ns l)) (m : Member τs τ)
    (f : Expr V τ → Code V ι (Expr V ρ)) : Stmt V ι ρ :=
  .bind (.ret (.un (.payload m) x)) fun p => (f (.var p)).toStmt

/-- Runs the code for the alternative that the sum `x` holds, from among
`rest`, which `place` finds among the sum's: one comparison for each
alternative up to the one held, and none for the last. -/
def Arms.dispatch (x : Expr V (.sum τs ns l)) : (rest : List Ty) →
    (∀ {a : Ty}, Member rest a → Member τs a) → Arms V ι ρ rest → Stmt V ι ρ
  | [], _, () => .panic invalidTag
  | [_], place, (f, ()) => Arms.run x (place .here) f
  | _ :: _ :: _, place, (f, fs) =>
    .ite (.un (.is (place .here)) x) (Arms.run x (place .here) f)
      (dispatch x _ (fun m => place (.there m)) fs)

/-- Runs the code for the alternative a sum holds, given the value that the
alternative holds, and names what it computes: an exhaustive case analysis,
one arm for each alternative. -/
def Expr.cases (e : Expr V (.sum τs ns l)) (arms : Arms V ι ρ τs) : Code V ι (Expr V ρ) := do
  let x ← val e
  .stmt (Arms.dispatch x τs (fun m => m) arms)

/-- What code computes on each path of a case analysis: a value of the
language, or nothing. -/
class Joins (V : Ty → Type) (α : Type) where
  /-- The type of what the paths compute. -/
  ty : Ty
  /-- Code as a path. -/
  join : {ι : Operand} → Code V ι α → Code V ι (Expr V ty)
  /-- The paths as code. -/
  split : {ι : Operand} → Code V ι (Expr V ty) → Code V ι α

instance : Joins V (Expr V τ) := ⟨τ, id, id⟩

instance : Joins V Unit where
  ty := .unit
  join m := do m; pure (.const ())
  split m := do let _ ← m; pure ()

/-- Keep a complete action inside its own statement. Use this when a
permission is granted to just this action, or its result must be forced
before the continuation. Ordinary actions compose directly with `←`. -/
abbrev Code.block (m : Code V ι α) [j : Joins V α] : Code V ι α :=
  j.split (.stmt (j.join m).toStmt)

/-- Runs the code when the condition holds. -/
def whenever (c : Expr V .bool) (t : Code V ι Unit) : Code V ι Unit :=
  .exec (.ite c t.toUnit (.ret (.const ())))

/-- Runs the body for each index below a count, threading a value. -/
def forRange (n : Expr V .u256) (init : α)
    (body : Expr V .u256 → α → Code V ι α) {σ} [a : Expression V α σ] : Code V ι α :=
  match a.exact with
  | .same => .stmt (.loop n init fun i acc => (body (.var i) (.var acc)).toStmt)

/-- The change of statements that code around them makes. -/
def Wrap.ofCode
    (around : {V : Ty → Type} → {τ : Ty} → Code V ι (Expr V τ) → Code V ι (Expr V τ)) :
    Wrap ι :=
  ⟨fun st => (around (.stmt st)).toStmt⟩

/-- The expression type chosen by a source type. An alias can carry record
projections or sum eliminators. Its representation must be exactly the
ordinary expression at the type's ABI index. -/
class AsExpr (α : Type) (τ : Ty) (E : outParam ((Ty → Type) → Type)) where
  exact : Expr.Alias (fun V => Expr V τ) E

instance (priority := low) {τ : Ty} [Value α τ] :
    AsExpr α τ (fun V => Expr V τ) := ⟨.same⟩

/-- A Lean type that stands for a type of the language is an operand: its
wire type with the names of its expressions and of its values. -/
instance {α : Type} {τ : Ty} [value : Value α τ] {E} [e : AsExpr α τ E] :
    CoeDep Type α Operand :=
  ⟨τ, E, e.exact, α, value⟩

/-!
## Signatures written out

An author writes a signature as lists of types: `Action [Address, U256]
Terms`. Its meaning is a fold over those lists. Lean's editor support and
instance search read a variable's type as it is written, so a parameter
whose type is still a step of that fold has no field notation, completion
or arithmetic. The classes below compute the type once, when the signature
is elaborated: `Expr V .address → Expr V .u256 → Code V ι (Terms.Expr V)`.
Each also carries the function that the written-out type stands for, so
nothing is cast. A list or operand that is still a variable keeps the fold.
-/

/-- The name of an operand's expressions, read off the operand where it is
written out. Lean then sees the name itself, such as `Terms.Expr V`, so
field notation and completion work on what code binds. -/
class Operand.Named (o : Operand) (E : outParam ((Ty → Type) → Type)) where
  /-- An ordinary expression of the operand's type, under its name. -/
  named : {V : Ty → Type} → (M : Type → Type) → M (Expr V o.ty) → M (E V)

instance Operand.Named.written {τ : Ty} {E : (Ty → Type) → Type} {valid host value} :
    Operand.Named ⟨τ, E, valid, host, value⟩ E where
  named _ x :=
    match valid, x with
    | .same, x => x

/-- An operand that is not written out keeps its own projection. -/
instance (priority := low) Operand.Named.any {o : Operand} : Operand.Named o o.expr where
  named _ x :=
    match o, x with
    | ⟨_, _, .same, _, _⟩, x => x

/-- The type of an operand's expressions at one type of variables, under
its name. Code with no argument to read its operand from, such as
`immutable`, gets it from the type that is expected of it. Lean matches
that type as a whole, such as `Expr V .address`, which it cannot split into
a name and its variables. -/
class Operand.NamedAt (o : Operand) (V : Ty → Type) (R : outParam Type) where
  /-- An ordinary expression of the operand's type, under its name. -/
  named : (M : Type → Type) → M (Expr V o.ty) → M R

instance Operand.NamedAt.ofNamed {o : Operand} {E : (Ty → Type) → Type} [name : o.Named E] :
    o.NamedAt V (E V) :=
  ⟨name.named⟩

/-- Name the result of a read without changing the place or its layout. -/
@[instance_reducible] def ReadAs (V : Ty → Type) (result : Operand) (P : Type)
    (_ : {ι : Operand} → P → Code V ι (Expr V result.ty)) := P

def ReadAs.load {V : Ty → Type} {result : Operand} {P : Type}
    {read : {ι : Operand} → P → Code V ι (Expr V result.ty)} (p : ReadAs V result P read)
    {E : (Ty → Type) → Type} [name : result.Named E] : Code V ι (E V) :=
  name.named (Code V ι) (read p)

/-- The type-level right fold must reduce during instance search, before
Lean decides whether the result is an expression or a host value. -/
abbrev Operand.arrows (V : Ty → Type) (α : Type) : List Operand → Type
  | [] => α
  | p :: ps => p.expr V → arrows V α ps

/-- Curry arguments at a wire signature. -/
abbrev Curried (V : Ty → Type) (α : Type) : List Ty → Type
  | [] => α
  | t :: ts => Expr V t → Curried V α ts

/-- A method's logic as a Lean function of each argument. -/
abbrev Handler (V : Ty → Type) (ι : Operand) (α : Type) := Curried V (Code V ι α)

namespace Handler

/-- The function of the language a handler that returns a value is. -/
def toFn : {params : List Ty} → Handler V ι (Expr V result) params → Fn V ι params result
  | [], h => Code.toStmt h
  | _ :: _, h => fun x => toFn (h (.var x))

/-- The function of the language a handler that returns nothing is. -/
def toUnitFn : {params : List Ty} → Handler V ι Unit params → Fn V ι params .unit
  | [], h => Code.toUnit h
  | _ :: _, h => fun x => toUnitFn (h (.var x))

/-- Code of all the arguments, as a Lean function of each. -/
def ofArgs : {params : List Ty} → (Args V params → Code V ι α) → Handler V ι α params
  | [], f => f ()
  | _ :: _, f => fun x => ofArgs fun xs => f (x, xs)

end Handler

/-- A method with an empty tuple as result has no return value. -/
abbrev Sig.Return (τ : Ty) (E : Type) : Type :=
  match τ with
  | .tuple [] [] => Unit
  | _ => E

abbrev Sig.Out (V : Ty → Type) (τ : Ty) := Sig.Return τ (Expr V τ)

/-- A handler specified by an ABI alone, with no source type names, in a
contract whose constructor installs a value of `ι`. -/
abbrev Sig.Action (ι : Operand) (params : List Ty) (result : Ty) : Type 1 :=
  {V : Ty → Type} → Curried V (Code V ι (Sig.Out V result)) params

/-- The body a handler makes: it returns the expression the code gives, or
the empty tuple after code that gives nothing. -/
def Sig.Out.fn {params : List Ty} : (τ : Ty) →
    Curried V (Code V ι (Sig.Out V τ)) params → Fn V ι params τ
  | .tuple [] [], h => Handler.toUnitFn h
  | .tuple [] (_ :: _), h | .tuple (_ :: _) _, h | .uint _, h | .int _, h | .address, h
  | .bool, h | .fixed _, h | .bytes, h | .string, h | .array _, h | .vector _ _ _, h
  | .wide _, h | .sum _ _ _, h => Handler.toFn h

/-- Whether a method with this result returns a value: every type but the
empty tuple. -/
@[reducible] def Sig.returns : Ty → Bool
  | .tuple [] [] => false
  | _ => true

/-- A Boolean that computes to true. An instance guarded by it applies
where the computation finishes and gives way to a general one elsewhere. -/
class Sig.IsTrue (b : Bool) : Prop where
  holds : b = true

instance : Sig.IsTrue true := ⟨rfl⟩

/-- What code that returns an operand gives, written out: nothing for the
empty tuple and otherwise the operand's expressions under their name. -/
class Operand.Returns (r : Operand) (R : outParam ((Ty → Type) → Type)) where
  /-- The statement that the code is. -/
  stmt : {V : Ty → Type} → {ι : Operand} → Code V ι (R V) → Stmt V ι r.ty

instance Operand.Returns.unit {E : (Ty → Type) → Type} {valid host value} :
    Operand.Returns ⟨.tuple [] [], E, valid, host, value⟩ (fun _ => Unit) :=
  ⟨Code.toUnit⟩

instance Operand.Returns.value {τ : Ty} {E : (Ty → Type) → Type} {valid host value}
    [Sig.IsTrue (Sig.returns τ)] : Operand.Returns ⟨τ, E, valid, host, value⟩ E where
  stmt code :=
    match valid, code with
    | .same, code => code.toStmt

/-- An operand that is not written out keeps the choice for later. -/
instance (priority := low) Operand.Returns.any {r : Operand} :
    Operand.Returns r (fun V => Sig.Return r.ty (r.expr V)) where
  stmt code :=
    match r, code with
    | ⟨τ, _, .same, _, _⟩, code => Sig.Out.fn (params := []) τ code

/-- The function of the language over each argument of a fold, given the
statement that its final value is. -/
def Operand.arrows.fn {ρ : Ty} (final : α → Stmt V ι ρ) :
    {ps : List Operand} → Operand.arrows V α ps → Fn V ι (ps.map Operand.ty) ρ
  | [], x => final x
  | ⟨_, _, .same, _, _⟩ :: _, f => fun x => fn final (f (.var x))

/-- The final value of a fold at some arguments. -/
def Operand.arrows.result :
    {ps : List Operand} → Operand.arrows V α ps → Args V (ps.map Operand.ty) → α
  | [], x, _ => x
  | ⟨_, _, .same, _, _⟩ :: _, f, (x, xs) => result (f x) xs

theorem Operand.arrows.apply_fn {ρ : Ty} (final : α → Stmt Ty.denote ι ρ) :
    {ps : List Operand} → (f : Operand.arrows Ty.denote α ps) →
    (xs : Values (ps.map Operand.ty)) →
      Fn.apply (fn final f) xs = final (result f (Values.vars xs))
  | [], _, _ => rfl
  | ⟨_, _, .same, _, _⟩ :: _, f, (x, xs) => apply_fn final (f (.var x)) xs

/-- The function of the language over each argument at a wire signature. -/
def Curried.fn {ρ : Ty} (final : α → Stmt V ι ρ) :
    {ts : List Ty} → Curried V α ts → Fn V ι ((ts.map Operand.of).map Operand.ty) ρ
  | [], x => final x
  | _ :: _, f => fun x => fn final (f (.var x))

/-- The final value of a curried function at some arguments. -/
def Curried.result :
    {ts : List Ty} → Curried V α ts → Args V ((ts.map Operand.of).map Operand.ty) → α
  | [], x, _ => x
  | _ :: _, f, (x, xs) => result (f x) xs

theorem Curried.apply_fn {ρ : Ty} (final : α → Stmt Ty.denote ι ρ) :
    {ts : List Ty} → (f : Curried Ty.denote α ts) →
    (xs : Values ((ts.map Operand.of).map Operand.ty)) →
      Fn.apply (fn final f) xs = final (result f (Values.vars xs))
  | [], _, _ => rfl
  | _ :: _, f, (x, xs) => apply_fn final (f (.var x)) xs

/-- The arguments of a signature before a final type, written out: each
has the type its author named, such as `Terms.Expr V`. It carries the
function of the language that such a function is, and what makes it that
one: at some values it is the statement of the final value there. -/
class Operand.Arrows (ps : List Operand) (Final : (Ty → Type) → Type)
    (F : outParam ((Ty → Type) → Type)) where
  /-- The function of the language over each argument, given the statement
  that the final value is. -/
  fn : {V : Ty → Type} → {ι : Operand} → {ρ : Ty} → (Final V → Stmt V ι ρ) → F V →
    Fn V ι (ps.map Operand.ty) ρ
  /-- The final value at some arguments. -/
  result : {V : Ty → Type} → F V → Args V (ps.map Operand.ty) → Final V
  apply_fn : ∀ {ι : Operand} {ρ : Ty} (final : Final Ty.denote → Stmt Ty.denote ι ρ)
    (f : F Ty.denote) (xs : Values (ps.map Operand.ty)),
    Fn.apply (fn final f) xs = final (result f (Values.vars xs))

instance Operand.Arrows.nil {Final : (Ty → Type) → Type} : Operand.Arrows [] Final Final where
  fn final x := final x
  result x _ := x
  apply_fn _ _ _ := rfl

instance Operand.Arrows.cons {τ : Ty} {E : (Ty → Type) → Type} {valid host value}
    {ps : List Operand} {Final F : (Ty → Type) → Type} [rest : Operand.Arrows ps Final F] :
    Operand.Arrows (⟨τ, E, valid, host, value⟩ :: ps) Final (fun V => E V → F V) where
  fn final f :=
    match valid, f with
    | .same, f => fun x => rest.fn final (f (.var x))
  result f xs :=
    match valid, f with
    | .same, f => rest.result (f xs.1) xs.2
  apply_fn final f xs :=
    match valid, f, xs with
    | .same, f, (x, xs) => rest.apply_fn final (f (.var x)) xs

/-- A wire signature has no names to keep. -/
instance Operand.Arrows.wire {ts : List Ty} {Final : (Ty → Type) → Type} :
    Operand.Arrows (ts.map Operand.of) Final (fun V => Curried V (Final V) ts) where
  fn final f := Curried.fn final f
  result f xs := Curried.result f xs
  apply_fn final f xs := Curried.apply_fn final f xs

/-- A list that is not written out keeps the fold. -/
instance (priority := low) Operand.Arrows.any {ps : List Operand}
    {Final : (Ty → Type) → Type} :
    Operand.Arrows ps Final (fun V => Operand.arrows V (Final V) ps) where
  fn final f := Operand.arrows.fn final f
  result f xs := Operand.arrows.result f xs
  apply_fn final f xs := Operand.arrows.apply_fn final f xs

/-- An action's type at one representation of variables, beside the
signature it was written with and how that signature was written out. The
type is `body`. Lean reads the rest back from here when the action is
passed on, as a constructor is to `Module.deployed`, so the function of
the language it stands for is found once, where its author wrote it. -/
@[reducible] def Action.Signed (_V : Ty → Type) (body : Type) (ι : Operand)
    (params : List Operand) (result : Operand) {R F : (Ty → Type) → Type}
    (_returns : result.Returns R)
    (_arrows : Operand.Arrows params (fun V => Code V ι (R V)) F) : Type :=
  body

/-- The function of the language that an action is. -/
def Action.Signed.fn {params : List Operand} {result : Operand} {R F : (Ty → Type) → Type}
    {returns : result.Returns R} {arrows : Operand.Arrows params (fun V => Code V ι (R V)) F}
    (action : Action.Signed V (F V) ι params result returns arrows) :
    Fn V ι (params.map Operand.ty) result.ty :=
  arrows.fn returns.stmt action

/-- The type of `Action.Given`, written out. -/
class Action.Given.Written (ι : Operand) (params : List Operand) (result : Operand)
    (T : outParam (Type 1)) : Prop

instance {params : List Operand} {result : Operand} {R F : (Ty → Type) → Type}
    [returns : result.Returns R] [arrows : Operand.Arrows params (fun V => Code V ι (R V)) F] :
    Action.Given.Written ι params result
      ({V : Ty → Type} → Action.Signed V (F V) ι params result returns arrows) :=
  ⟨⟩

/-- A DSL function of a contract whose constructor returns `ι`, written
with its argument and result types. Inside, `immutable` is that value:
`Action.Given Terms [U256] Unit` can read the terms and runs only where
they are installed. -/
abbrev Action.Given (ι : Operand) (params : List Operand) (result : Operand) {T : Type 1}
    [Action.Given.Written ι params result T] : Type 1 :=
  T

/-- The type of `Action`, written out. -/
class Action.Written (params : List Operand) (result : Operand) (T : outParam (Type 1)) : Prop

instance {params : List Operand} {result : Operand} {R : (Ty → Type) → Type}
    {F : Operand → (Ty → Type) → Type} [returns : result.Returns R]
    [arrows : ∀ ι, Operand.Arrows params (fun V => Code V ι (R V)) (F ι)] :
    Action.Written params result
      ({ι : Operand} → {V : Ty → Type} →
        Action.Signed V (F ι V) ι params result returns (arrows ι)) :=
  ⟨⟩

/-- A DSL function written with its argument and result types, for every
contract: it depends on nothing a constructor installs. The names
of record and sum types survive a call, so projections work on the inferred
result of `let t ← readTerms account`. -/
abbrev Action (params : List Operand) (result : Operand) {T : Type 1}
    [Action.Written params result T] : Type 1 :=
  T

/-- What runs once to set a contract up: at deployment, or where a proxy is
initialized. Its result is what the contract installs, the `immutable` of
every method. It is written for every contract, so it depends on nothing
installed and runs before any value is. -/
abbrev Constructor (params : List Operand) (result : Operand) {T : Type 1}
    [Action.Written params result T] : Type 1 :=
  T

/-- The type of `Action.On`, written out. `store` is the type of the
storage argument at each type of variables. -/
class Action.On.Written (store : (Ty → Type) → Type) (params : List Operand) (result : Operand)
    (T : outParam (Type 1)) : Prop

instance {store : (Ty → Type) → Type} {params : List Operand} {result : Operand}
    {R : (Ty → Type) → Type} {F : Operand → (Ty → Type) → Type} [returns : result.Returns R]
    [arrows : ∀ ι, Operand.Arrows params (fun V => Code V ι (R V)) (F ι)] :
    Action.On.Written store params result
      ({ι : Operand} → {V : Ty → Type} → store V →
        Action.Signed V (F ι V) ι params result returns (arrows ι)) :=
  ⟨⟩

/-- A storage argument shares the invocation's variables. Only `params`
appear on the wire. The action is written for every contract. -/
abbrev Action.On (α : Type) {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S]
    (params : List Operand) (result : Operand) {T : Type 1}
    [Action.On.Written (fun V => Store V α) params result T] : Type 1 :=
  T

/-- The type of `Action.On.Given`, written out. -/
class Action.On.Given.Written (ι : Operand) (store : (Ty → Type) → Type)
    (params : List Operand) (result : Operand) (T : outParam (Type 1)) : Prop

instance {store : (Ty → Type) → Type} {params : List Operand} {result : Operand}
    {R F : (Ty → Type) → Type} [returns : result.Returns R]
    [arrows : Operand.Arrows params (fun V => Code V ι (R V)) F] :
    Action.On.Given.Written ι store params result
      ({V : Ty → Type} → store V → Action.Signed V (F V) ι params result returns arrows) :=
  ⟨⟩

/-- An action over a storage argument, in a contract whose constructor
returns `ι`: inside, `immutable` is that value. -/
abbrev Action.On.Given (ι : Operand) (α : Type) {σ : Shape} {S : (Ty → Type) → Type}
    [Storable α σ S] (params : List Operand) (result : Operand) {T : Type 1}
    [Action.On.Given.Written ι (fun V => Store V α) params result T] : Type 1 :=
  T

/-- The type of `Formula`, written out. -/
class Formula.Written (params : List Operand) (result : Operand) (T : outParam (Type 1)) : Prop

instance {params : List Operand} {result : Operand} {E F : (Ty → Type) → Type}
    [result.Named E] [Operand.Arrows params E F] :
    Formula.Written params result ({V : Ty → Type} → F V) :=
  ⟨⟩

/-- A pure expression helper, such as `Formula [Address, U256] Bytes32`. -/
abbrev Formula (params : List Operand) (result : Operand) {T : Type 1}
    [Formula.Written params result T] : Type 1 :=
  T

namespace Sig

/-- Options for a call through a signature. Only payable signatures
admit an ether amount. -/
structure Options (V : Ty → Type) (sig : Sig) where
  ether : Ether V sig.mutability
  gas : CallGas

/-- Set the gas operand for one call, for example
`(sig.withGas (.request 50000)).invoke token recipient amount`. -/
def withGas (sig : Sig) (gas : CallGas) : Options V sig := ⟨.none, gas⟩

/-- A payable call, optionally with a gas limit. -/
def paying (sig : Sig) (amount : Expr V .u256) (gas : CallGas := .all)
    (payable : sig.mutability = .payable := by
      derived first
        | decide
        | refuse "This method is not payable, so a call of it carries no ether. Declare the \
            method `Payable` in its interface, or call it without ether.") : Options V sig :=
  ⟨.some amount payable, gas⟩

namespace Options

def invoke {sig : Sig} (p : Options V sig) (target : Expr V .address) :
    Handler V ι (Expr V sig.result) sig.params :=
  .ofArgs fun xs => .stmt (.call target sig p.ether xs p.gas)

def exec {sig : Sig} (p : Options V sig) (target : Expr V .address) :
    Handler V ι Unit sig.params :=
  .ofArgs fun xs => .discard (.call target sig p.ether xs p.gas)

end Options

/-- Calls a method of another contract and names what it returns. -/
def invoke (sig : Sig) (target : Expr V .address) :
    Handler V ι (Expr V sig.result) sig.params :=
  (sig.withGas .all).invoke target

/-- Calls the method of another contract for what it does. -/
def exec (sig : Sig) (target : Expr V .address) : Handler V ι Unit sig.params :=
  (sig.withGas .all).exec target

end Sig

/-- Raw STATICCALL. No selector or ABI envelope is added. The returned
bytes belong to this call and survive later calls, even on failure. -/
def staticCall (target : Expr V .address) (data : Expr V .bytes)
    (gas : CallGas := .all) : Code V ι (Expr V .bool × Expr V .bytes) := do
  let reply ← Code.stmt (Stmt.staticCall (target, data, ()) gas)
  return (.get .here reply, .get (.there .here) reply)

/-- Call with arbitrary input and optional wei. A revert or insufficient
balance returns false. An account without code can succeed. -/
def rawCall (target : Expr V .address) (data : Expr V .bytes)
    (value : Expr V .u256 := .const 0) (gas : CallGas := .all) : Code V ι (Expr V .bool) :=
  .stmt (.rawCall (target, value, data, ()) gas)

/-- Run trusted implementation code with this account's storage, sender
and value. A failed child returns false. Success includes an empty account.
The implementation must respect the caller's layout and invariants. -/
def delegateCall (target : Expr V .address) (data : Expr V .bytes)
    (gas : CallGas := .all) : Code V ι (Expr V .bool) :=
  .stmt (.delegateCall (target, data, ()) gas)

/-- Deploy init code, including any constructor arguments. The address
is zero on creation failure. Inputs over 49152 bytes revert the caller. -/
def create (init : Expr V .bytes) (value : Expr V .u256 := .const 0) :
    Code V ι (Expr V .address) :=
  .stmt (.create (init, value, ()))

/-- Deploy at the address derived from this contract, the salt and the
init code. Even salt zero uses CREATE2. Failure returns zero, except
that oversized init code reverts the caller. -/
def create2 (init : Expr V .bytes) (salt : Expr V .u256) (value : Expr V .u256 := .const 0) :
    Code V ι (Expr V .address) :=
  .stmt (.create2 (init, salt, value, ()))

/-- The value the contract's constructor returned, read from the code
image. Its type is the one the surrounding code declares, such as `Terms`
in `IEscrow.Impl.Given Terms`, and deployment accepts that code only
behind a constructor that returns it. Code written for every contract,
such as an `Action`, a `Constructor` or an `IEscrow.Impl`, has no installed
value, and a read there is rejected. -/
def immutable {R : Type} [name : ι.NamedAt V R] : Code V ι R :=
  name.named (Code V ι) (.stmt .immutable)

/-- Send ether and observe only the status. No return data is copied. -/
def trySendEther (target : Expr V .address) (amount : Expr V .u256)
    (gas : CallGas := .all) : Code V ι (Expr V .bool) :=
  .stmt (.transfer target amount gas .flag)

/-- Send ether, propagating a rejection by default. Supplying a local
failure action such as `onFailure := some (Error.revert .TransferFailed)` avoids
copying even a very large revert payload. -/
def sendEther (target : Expr V .address) (amount : Expr V .u256)
    (gas : CallGas := .all) (onFailure : Option (Code V ι Empty) := none) : Code V ι Unit :=
  match onFailure with
  | none => .exec (.transfer target amount gas .bubble)
  | some fail => do requireElse (← trySendEther target amount gas) fail

/-- The ether an account holds. -/
def etherOf (account : Expr V .address) : Code V ι (Expr V .u256) := .stmt (.balance account)

/-- The complete input of the current call. Constructor arguments live in
the deployment image, so constructors see an empty message. -/
def msgData : Code V ι (Expr V .bytes) := .stmt .calldata

/-- Test for nonempty runtime code. Native precompiles can run without code. -/
def hasCode (account : Expr V .address) : Code V ι (Expr V .bool) := .stmt (.hasCode account)

/-- What a contract does with ether sent alone, written as code. It is the
value of a deployment's `receive` option:
`(receive := Receiver.ofCode impl.deposit)`. -/
def Receiver.ofCode (code : {V : Ty → Type} → Code V ι Unit) : Option (Receiver ι) :=
  some ⟨code.toUnit, []⟩

namespace Method

/-- The mutability of a method that may write. -/
def writing (payable : Bool) : Mutability := if payable then .payable else .nonpayable

theorem writing_ne_view (payable : Bool) : writing payable ≠ .view := by
  cases payable <;> simp [writing]

/-- A method that returns a value. -/
def returning (name : String) (params : List Ty) (result : Ty)
    (handler : {V : Ty → Type} → Handler V ι (Expr V result) params)
    (payable : Bool := false) : Method ι :=
  { name, params, result, mutability := writing payable, body := Handler.toFn handler,
    reads := fun view => absurd view (writing_ne_view payable) }

/-- A method that returns nothing. -/
def procedure (name : String) (params : List Ty)
    (handler : {V : Ty → Type} → Handler V ι Unit params) (payable : Bool := false) :
    Method ι :=
  { name, params, mutability := writing payable, body := Handler.toUnitFn handler,
    reads := fun view => absurd view (writing_ne_view payable) }

/-- A method that returns a value and writes nothing, with the proof of
it, which `view_proof` finds by following the handler's statements. -/
def view (name : String) (params : List Ty) (result : Ty)
    (handler : {V : Ty → Type} → Handler V ι (Expr V result) params)
    (reads : Mutability.view = .view →
      Fn.All Stmt.ReadOnly (Handler.toFn (V := Ty.denote) handler) := by view_proof) :
    Method ι :=
  { name, params, result, mutability := .view, body := Handler.toFn handler, reads }

end Method

namespace Module

/-- The module of some methods. -/
def ofMethods (methods : List (Method ι)) : Module ι := { methods }

/-- The default constructor takes no arguments and has no effects. -/
def noInit : Constructor [] Unit := pure ()

open Lean Elab Tactic Meta in
/-- Proves that a constructor returns the value the code reads with
`immutable`, or names the two types that differ. A module written for
every contract reads nothing, so it takes the constructor's result. -/
elab "installs_proof" : tactic => Derived.guard (complete := false) <| withMainContext do
  let goal ← getMainGoal
  let some (_, result, read) := (← instantiateMVars (← goal.getType)).eq?
    | throwError "installs_proof proves that a constructor returns what the methods read"
  -- A module for every contract has no installed type yet and takes the result.
  unless ← isDefEq result read do
    let read ← Derived.inline read
    if ← isDefEq result (mkConst ``Omegyu.Operand.unit) then
      throwError "This code reads `immutable` as `{read}`, the value that its constructor \
        installs. Pass a constructor that returns `{read}`."
    throwError "The constructor returns `{← Derived.inline result}`, but this code reads \
      `immutable` as `{read}`. Return what the code reads, or write the code for the type \
      that the constructor returns."
  goal.assign (← mkEqRefl result)
  replaceMainGoal []

/-- Deploy behind a constructor, with its ABI. The constructor returns the
value the module's methods read with `immutable`: a module of
`Impl.Given Terms` deploys only behind a constructor that returns `Terms`,
which `installs` checks. A record with the same fields under another name
is another value. A non-unit result is embedded in the runtime.
Explicit root placements follow references through composition. Unpinned
roots get independent ERC-7201 namespaces. Pass `(layout := .use myLayout)`
to provide a checked layout instead. -/
def deployed (m : Module ι) (name : String) {ctorParams : List Operand} {result : Operand}
    {R : (Ty → Type) → Type} {F : Operand → (Ty → Type) → Type} {returns : result.Returns R}
    {arrows : ∀ κ, Operand.Arrows ctorParams (fun V => Code V κ (R V)) (F κ)}
    (ctor : {κ : Operand} → {V : Ty → Type} →
        Action.Signed V (F κ V) κ ctorParams result returns (arrows κ) := by
      exact Omegyu.Module.noInit)
    (installs : result = ι := by installs_proof)
    (ctorPayable : Bool := false) (receive : Option (Receiver ι) := none)
    (declared : Declared := .inferred)
    (fixed : result.ty.dynamic = false := by fixed_proof)
    (layout : Layout.For
        (gathered Stmt.touched (Action.Signed.fn (ι := .unit) ctor) (entered m.methods receive))
        (gathered Stmt.pins (Action.Signed.fn (ι := .unit) ctor) (entered m.methods receive)) :=
      by derived exact Omegyu.Layout.For.inferred _ _)
    (emits : declared.Emits
      (gathered Stmt.emitted (Action.Signed.fn (ι := .unit) ctor)
        (entered m.methods receive)) := by
      declared_proof)
    (raises : declared.Raises
      (gathered Stmt.raised (Action.Signed.fn (ι := .unit) ctor)
        (entered m.methods receive)) := by
      declared_proof)
    (conforms : Interface.Conform m.interfaces m.methods := by implements_proof)
    (uniform : UniformBodies (Action.Signed.fn (ι := .unit) ctor) m.methods receive := by
      uniform_proof)
    (ownership : Ownership (Action.Signed.fn (ι := .unit) ctor) (entered m.methods receive) :=
      by ownership_proof) :
    Contract :=
  { name, ctorParams := ctorParams.map Operand.ty, ctorPayable, immutables := ι
    -- Only the constructor is retyped at the installed value. Every other
    -- field is the module's own, whatever the evidence.
    ctor := fun {V} =>
      match result, installs, Action.Signed.fn (ι := .unit) (V := V) ctor with
      | _, rfl, fn => fn
    fixed := by subst installs; exact fixed
    layout := layout.layout, methods := m.methods, receive
    ownership := by subst installs; exact ownership
    placed := by subst installs; exact layout.placed
    declared
    emits := by subst installs; exact emits
    raises := by subst installs; exact raises
    interfaces := m.interfaces, conforms
    uniform := by subst installs; exact uniform }

end Module

/-- A storage cell that names one instance of a part, such as where a
token keeps its supply. -/
structure Part.Cell where
  {τ : Ty}
  ref : Ref Ty.denote (.value τ)

namespace Part.Cell

/-- Two cells that no call confuses: they are in different regions, under
different roots, or at paths that never lead to the same place. -/
def Distinct (a b : Part.Cell) : Prop :=
  a.ref.region ≠ b.ref.region ∨ a.ref.name ≠ b.ref.name ∨
    ∀ c path, a.ref.path.eval c = .ok path → b.ref.path.eval c ≠ .ok path

/-- Two cells in different regions or under different roots, which their
declarations decide. -/
def Apart (a b : Part.Cell) : Prop :=
  a.ref.region ≠ b.ref.region ∨ a.ref.name ≠ b.ref.name

instance : DecidableRel Apart := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem Apart.distinct {a b : Part.Cell} : a.Apart b → a.Distinct b
  | .inl region => .inl region
  | .inr name => .inr (.inl name)

/-- Whether every two cells of a list are apart, as a computation. It
reads the cells' declarations only, so it finishes for the parts of a
contract that is still a function of other values. -/
def apart : List Part.Cell → Bool
  | [] => true
  | a :: rest => rest.all (fun b => decide (a.Apart b)) && apart rest

/-- Cells apart by their declarations are pairwise distinct. -/
theorem distinct_of_apart :
    {cells : List Part.Cell} → apart cells = true → cells.Pairwise Distinct
  | [], _ => .nil
  | a :: rest, holds => by
    simp only [apart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at holds
    exact .cons (fun b mem => (holds.1 b mem).distinct) (distinct_of_apart holds.2)

end Part.Cell

/-- Decide that the parts of a contract are set up at different cells.
Cells under one root at different paths need the evidence written out. -/
macro "distinct_proof" : tactic =>
  `(tactic| derived first
    | exact Omegyu.Part.Cell.distinct_of_apart (Eq.refl true)
    | refuse "Two parts of this contract are set up at the same storage cell, so the second \
        would set up again what the first did. Give one of them storage of its own, or pass \
        `distinct :=` when the cells are under one root at different paths.")

/-- A module with the constructor that installs what its methods read: the
unit that contracts are made of. One part deploys as a contract, and so do
several side by side: `a ++ b` takes the arguments of both, runs each
constructor and gives each module its own value, so no value is threaded
by hand or read by the wrong module. `params` are the constructor's
arguments and `ι` is the value it returns. -/
structure Part (params : List Operand) (ι : Operand) where
  /-- What runs once with the arguments and returns the value that the
  methods read. It is written for every contract, so it also runs where a
  proxy is initialized. -/
  setup : {κ : Operand} → {V : Ty → Type} → Fn V κ (params.map Operand.ty) ι.ty
  /-- The methods, which read that value with `immutable`. -/
  module : Module ι
  /-- The cells that name the instances the part sets up. A contract takes
  parts set up at different cells only, so none is set up twice. -/
  cells : List Part.Cell := []
  /-- The storage the part reserves, which the entry that sets it up
  carries and a contract checks against all its code. -/
  claims : List Reservation := []

/-- The part as the one instance at a storage cell: a contract that takes
it takes no other part set up there. A reusable component names the cell
its constructor sets up, as a token does where it keeps its supply. -/
def Part.once {params : List Operand} (p : Part params ι) {τ : Ty}
    (cell : Ref Ty.denote (.value τ)) : Part params ι :=
  { p with cells := ⟨cell⟩ :: p.cells }

/-- Check that a part reserves no storage, which only the entry that sets
it up behind a proxy can carry. -/
macro "direct_proof" : tactic =>
  `(tactic| derived first
    | rfl
    | refuse "This part keeps its value in storage, as code behind a proxy does, so it has no \
        constructor to deploy with. Deploy it with `proxied`, or leave `kept` out to install \
        the value in the code.")

/-- The module behind the constructor that installs what its methods read,
as a part to compose with others. `installs` checks the two against each
other, as `Module.deployed` does. -/
def Module.behind (m : Module ι) {params : List Operand} {result : Operand}
    {R : (Ty → Type) → Type} {F : Operand → (Ty → Type) → Type} {returns : result.Returns R}
    {arrows : ∀ κ, Operand.Arrows params (fun V => Code V κ (R V)) (F κ)}
    (ctor : {κ : Operand} → {V : Ty → Type} →
        Action.Signed V (F κ V) κ params result returns (arrows κ) := by
      exact Omegyu.Module.noInit)
    (installs : result = ι := by installs_proof) : Part params ι where
  setup := fun {κ V} =>
    match result, installs, Action.Signed.fn (ι := κ) (V := V) ctor with
    | _, rfl, fn => fn
  module := m

-- `distinct` and `direct` are checks alone: the contract keeps neither.
set_option linter.unusedVariables false in
/-- Deploy a part, or several composed with `++`, as a contract. Its
constructor takes the arguments of every part in order. What it returns is
embedded in the runtime once. Parts set up at one storage cell are
rejected. The other options are those of `Module.deployed`. -/
def Part.deployed {params : List Operand} (p : Part params ι) (name : String)
    (ctorPayable : Bool := false) (receive : Option (Receiver ι) := none)
    (declared : Declared := .inferred)
    (distinct : p.cells.Pairwise Part.Cell.Distinct := by distinct_proof)
    (direct : p.claims = [] := by direct_proof)
    (fixed : ι.ty.dynamic = false := by fixed_proof)
    (layout : Layout.For
        (gathered Stmt.touched (p.setup (κ := .unit)) (entered p.module.methods receive))
        (gathered Stmt.pins (p.setup (κ := .unit)) (entered p.module.methods receive)) :=
      by derived exact Omegyu.Layout.For.inferred _ _)
    (emits : declared.Emits
      (gathered Stmt.emitted (p.setup (κ := .unit)) (entered p.module.methods receive)) := by
      declared_proof)
    (raises : declared.Raises
      (gathered Stmt.raised (p.setup (κ := .unit)) (entered p.module.methods receive)) := by
      declared_proof)
    (conforms : Interface.Conform p.module.interfaces p.module.methods := by implements_proof)
    (uniform : UniformBodies (p.setup (κ := .unit)) p.module.methods receive := by
      uniform_proof)
    (ownership : Ownership (p.setup (κ := .unit)) (entered p.module.methods receive) :=
      by ownership_proof) :
    Contract :=
  { name, ctorParams := params.map Operand.ty, ctorPayable, immutables := ι
    ctor := p.setup, fixed
    layout := layout.layout, methods := p.module.methods, receive
    ownership, placed := layout.placed, declared, emits, raises
    interfaces := p.module.interfaces, conforms, uniform }

end Omegyu
