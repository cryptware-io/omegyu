import Omegyu.Lang.Code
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

variable {V : Ty → Type}

/-- Reverts with an error; nothing follows. -/
def revertWith (e : ErrorDecl) (args : Args V e.params) : Code V α :=
  fun _ _ => .revert e args

/-- Fails with Solidity's `Panic` of a code; nothing follows. -/
def panicWith (code : Nat) : Code V α :=
  fun _ _ => .panic code

/-- Goes on when the condition holds and runs `otherwise` when it does not:
code with no value to go on with, such as a revert or a panic. -/
def requireElse (c : Expr V .bool) (otherwise : Code V Empty) : Code V Unit :=
  fun ρ k => .ite c (k ()) (otherwise ρ nofun)

/-- Emits an event. -/
def emitEvent (e : EventDecl) (args : Args V e.params) : Code V Unit := .exec (.emit e args)

/-- An alias has only the identity constructor. Unlike a cast, matching
this witness exposes the original statement to the proof simplifier. -/
inductive Expr.Alias {α : Sort u} (x : α) : α → Type where
  | same : Alias x x

/-- Infer the wire index of an expression while preserving its name. -/
class Expression (V : Ty → Type) (E : Type) (τ : outParam Ty) where
  exact : Expr.Alias (Expr V τ) E

-- A discarded loop can leave the invocation parameter of its seed open.
-- The loop count fixes that parameter even when the body ignores the seed.
@[default_instance] instance : Expression V (Expr V τ) τ := ⟨.same⟩

/-- Both paths produce the same type, including its field projections. -/
def branch (c : Expr V .bool) (t e : Code V α) {τ} [a : Expression V α τ] : Code V α :=
  match a.exact with
  | .same => .stmt (.ite c t.toStmt e.toStmt)

/-- Solidity's panic for a value no member of an enum has: what the case
analysis of a sum fails with on a tag no alternative has. -/
def invalidTag : Nat := 0x21

/-- Code for each alternative of a sum, in order, run at the alternative's
place. -/
def Branches (V : Ty → Type) (τ : Ty) : List Shape → Type
  | [] => Unit
  | a :: as => (Ref V a → Code V (Expr V τ)) × Branches V τ as

/-- The code for an alternative. -/
def Branches.get : {alts : List Shape} → Branches V τ alts → Shape.Alt alts a → Ref V a →
    Code V (Expr V τ)
  | _ :: _, (f, _), .here => f
  | _ :: _, (_, fs), .there m => fs.get m

/-- Runs the code for the alternative, from index `i` on among `rest`,
whose index the tag is; fails with `invalidTag` past the last. -/
def Branches.dispatch (tag : Expr V .u256) : (i : Nat) → (rest : List Shape) →
    (∀ {a : Shape}, Shape.Alt rest a → Ref V a) → Branches V τ rest → Stmt V τ
  | _, [], _, () => .panic invalidTag
  | i, _ :: _, place, (f, fs) =>
    .ite (.bin .eq tag (.const (BitVec.ofNat 256 i))) (f (place .here)).toStmt
      (dispatch tag (i + 1) _ (fun m => place (.there m)) fs)

/-- Runs the code for the alternative a sum holds at its place, and names
what it computes: one read of the tag, then one comparison for each
alternative up to the one held.  Fails with `invalidTag` when the tag is no
alternative's index. -/
def Ref.cases (u : Ref V (.sum alts)) (branches : Branches V τ alts) : Code V (Expr V τ) := do
  let tag ← u.tag.load
  .stmt (branches.dispatch tag 0 alts fun m => u.alt m)

/-- Makes a sum hold an alternative, as the alternative last held it, and
gives its place. -/
def Ref.select (u : Ref V (.sum alts)) (m : Shape.Alt alts a) : Code V (Ref V a) := do
  u.tag.set (.const (BitVec.ofNat 256 m.index))
  return u.alt m

/-- Code for each alternative of a sum of values, in order, given the value
the alternative holds. -/
def Arms (V : Ty → Type) (ρ : Ty) : List Ty → Type
  | [] => Unit
  | a :: as => (Expr V a → Code V (Expr V ρ)) × Arms V ρ as

/-- The code for an alternative. -/
def Arms.get : {τs : List Ty} → Arms V ρ τs → Member τs τ → Expr V τ → Code V (Expr V ρ)
  | _ :: _, (f, _), .here => f
  | _ :: _, (_, fs), .there m => fs.get m

/-- Runs the code for an alternative of the sum `x`, given what it holds. -/
def Arms.run (x : Expr V (.sum τs ns l)) (m : Member τs τ) (f : Expr V τ → Code V (Expr V ρ)) :
    Stmt V ρ :=
  .bind (.ret (.un (.payload m) x)) fun p => (f (.var p)).toStmt

/-- Runs the code for the alternative that the sum `x` holds, from among
`rest`, which `place` finds among the sum's: one comparison for each
alternative up to the one held, and none for the last. -/
def Arms.dispatch (x : Expr V (.sum τs ns l)) : (rest : List Ty) →
    (∀ {a : Ty}, Member rest a → Member τs a) → Arms V ρ rest → Stmt V ρ
  | [], _, () => .panic invalidTag
  | [_], place, (f, ()) => Arms.run x (place .here) f
  | _ :: _ :: _, place, (f, fs) =>
    .ite (.un (.is (place .here)) x) (Arms.run x (place .here) f)
      (dispatch x _ (fun m => place (.there m)) fs)

/-- Runs the code for the alternative a sum holds, given the value that the
alternative holds, and names what it computes: an exhaustive case analysis,
one arm for each alternative. -/
def Expr.cases (e : Expr V (.sum τs ns l)) (arms : Arms V ρ τs) : Code V (Expr V ρ) := do
  let x ← val e
  .stmt (Arms.dispatch x τs (fun m => m) arms)

/-- What code computes on each path of a case analysis: a value of the
language, or nothing. -/
class Joins (V : Ty → Type) (α : Type) where
  /-- The type of what the paths compute. -/
  ty : Ty
  /-- Code as a path. -/
  join : Code V α → Code V (Expr V ty)
  /-- The paths as code. -/
  split : Code V (Expr V ty) → Code V α

instance : Joins V (Expr V τ) := ⟨τ, id, id⟩

instance : Joins V Unit where
  ty := .unit
  join m := do m; pure (.const ())
  split m := do let _ ← m; pure ()

/-- Keep a complete action inside its own statement. Use this when a
permission is granted to just this action, or its result must be forced
before the continuation. Ordinary actions compose directly with `←`. -/
abbrev Code.block (m : Code V α) [j : Joins V α] : Code V α :=
  j.split (.stmt (j.join m).toStmt)

/-- Runs the code when the condition holds. -/
def whenever (c : Expr V .bool) (t : Code V Unit) : Code V Unit :=
  .exec (.ite c t.toUnit (.ret (.const ())))

/-- Runs the body for each index below a count, threading a value. -/
def forRange (n : Expr V .u256) (init : α)
    (body : Expr V .u256 → α → Code V α) {σ} [a : Expression V α σ] : Code V α :=
  match a.exact with
  | .same => .stmt (.loop n init fun i acc => (body (.var i) (.var acc)).toStmt)

/-- The change of statements that code around them makes. -/
def Wrap.ofCode
    (around : {V : Ty → Type} → {τ : Ty} → Code V (Expr V τ) → Code V (Expr V τ)) : Wrap :=
  ⟨fun st => (around (.stmt st)).toStmt⟩

/-- The expression type chosen by a source type. An alias can carry record
projections or sum eliminators. Its representation must be exactly the
ordinary expression at the type's ABI index. -/
class AsExpr (α : Type) (τ : Ty) (E : outParam ((Ty → Type) → Type)) where
  exact : Expr.Alias (fun V => Expr V τ) E

instance (priority := low) {τ : Ty} [Value α τ] :
    AsExpr α τ (fun V => Expr V τ) := ⟨.same⟩

/-- Keep the name used for field notation alongside the wire type. -/
structure Operand where
  ty : Ty
  expr : (Ty → Type) → Type
  valid : Expr.Alias (fun V => Expr V ty) expr

instance {α : Type} {τ : Ty} [Value α τ] {E} [e : AsExpr α τ E] : CoeDep Type α Operand :=
  ⟨τ, E, e.exact⟩

instance : Coe Ty Operand := ⟨fun τ => ⟨τ, fun V => Expr V τ, .same⟩⟩

/-- Name the result of a read without changing the place or its layout. -/
@[instance_reducible] def ReadAs (V : Ty → Type) (result : Operand) (P : Type)
    (_ : P → Code V (Expr V result.ty)) := P

def ReadAs.load {V : Ty → Type} {result : Operand} {P : Type}
    {read : P → Code V (Expr V result.ty)} (p : ReadAs V result P read) :
    Code V (result.expr V) :=
  match result with
  | ⟨_, _, .same⟩ => read p

/-- Every argument keeps its own projection namespace, even when two
records have identical ABI types. The index also lets Lean infer the
constructor parameter list directly from its action. -/
abbrev Inputs (ts : List Ty) := { ps : List Operand // ps.map Operand.ty = ts }

abbrev Inputs.raw (ts : List Ty) : Inputs ts :=
  ⟨ts.map (fun (t : Ty) => (t : Operand)), by simp [List.map_map, Function.comp_def]⟩

abbrev Operand.inputs (ps : List Operand) : Inputs (ps.map Operand.ty) := ⟨ps, rfl⟩

/-- The type-level right fold must reduce during instance search, before
Lean decides whether the result is an expression or a host value. -/
abbrev Operand.arrows (V : Ty → Type) (α : Type) : List Operand → Type
  | [] => α
  | p :: ps => p.expr V → arrows V α ps

abbrev Inputs.curry (V : Ty → Type) (α : Type) (ts : List Ty) (xs : Inputs ts) : Type :=
  Operand.arrows V α xs.val

/-- Curry arguments at a wire signature. -/
abbrev Curried (V : Ty → Type) (α : Type) (params : List Ty) :=
  Inputs.curry V α params (.raw params)

/-- A pure expression helper, such as `Formula [Address, U256] Bytes32`. -/
abbrev Formula (params : List Operand) (result : Operand) : Type 1 :=
  {V : Ty → Type} → Inputs.curry V (result.expr V) (params.map Operand.ty) (Operand.inputs params)

/-- A method's logic as a Lean function of each argument. -/
abbrev Handler (V : Ty → Type) (α : Type) := Curried V (Code V α)

namespace Handler

/-- The function of the language a handler that returns a value is. -/
def toFn : {params : List Ty} → Handler V (Expr V result) params → Fn V params result
  | [], h => Code.toStmt h
  | _ :: _, h => fun x => toFn (h (.var x))

/-- The function of the language a handler that returns nothing is. -/
def toUnitFn : {params : List Ty} → Handler V Unit params → Fn V params .unit
  | [], h => Code.toUnit h
  | _ :: _, h => fun x => toUnitFn (h (.var x))

/-- Code of all the arguments, as a Lean function of each. -/
def ofArgs : {params : List Ty} → (Args V params → Code V α) → Handler V α params
  | [], f => f ()
  | _ :: _, f => fun x => ofArgs fun xs => f (x, xs)

end Handler

/-- A method with an empty tuple as result has no return value. -/
abbrev Sig.Return (τ : Ty) (E : Type) : Type :=
  match τ with
  | .tuple [] [] => Unit
  | _ => E

abbrev Sig.Out (V : Ty → Type) (τ : Ty) := Sig.Return τ (Expr V τ)

/-- A handler specified by an ABI alone, with no source type names. -/
abbrev Sig.Action (params : List Ty) (result : Ty) : Type 1 :=
  {V : Ty → Type} → Inputs.curry V (Code V (Sig.Return result (Expr V result))) params (.raw params)

/-- A DSL function written with its argument and result types. The names
of record and sum types survive a call, so projections work on the inferred
result of `let t ← readTerms account`. -/
abbrev Action (params : List Operand) (result : Operand) : Type 1 :=
  {V : Ty → Type} → Inputs.curry V (Code V (Sig.Return result.ty (result.expr V)))
    (params.map Operand.ty) (Operand.inputs params)

/-- A storage argument shares the invocation's variables. Only `params`
appear on the wire. -/
abbrev Action.On (α : Type) {σ : Shape} {S : (Ty → Type) → Type} [Storable α σ S]
    (params : List Operand) (result : Operand) :=
  {V : Ty → Type} → Store V α → Inputs.curry V (Code V (Sig.Return result.ty (result.expr V)))
    (params.map Operand.ty) (Operand.inputs params)

namespace Sig

/-- The body a handler makes: it returns the expression the code gives, or
the empty tuple after code that gives nothing. -/
def Out.fn {params : List Ty} : (τ : Ty) →
    Inputs.curry V (Code V (Sig.Return τ (Expr V τ))) params (.raw params) → Fn V params τ
  | .tuple [] [], h => Handler.toUnitFn h
  | .tuple [] (_ :: _), h | .tuple (_ :: _) _, h | .uint _, h | .int _, h | .address, h
  | .bool, h | .fixed _, h | .bytes, h | .string, h | .array _, h | .vector _ _ _, h
  | .wide _, h | .sum _ _ _, h => Handler.toFn h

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
    (payable : sig.mutability = .payable := by decide) : Options V sig :=
  ⟨.some amount payable, gas⟩

namespace Options

def invoke {sig : Sig} (p : Options V sig) (target : Expr V .address) :
    Handler V (Expr V sig.result) sig.params :=
  .ofArgs fun xs => .stmt (.call target sig p.ether xs p.gas)

def exec {sig : Sig} (p : Options V sig) (target : Expr V .address) : Handler V Unit sig.params :=
  .ofArgs fun xs => .discard (.call target sig p.ether xs p.gas)

end Options

/-- Calls a method of another contract and names what it returns. -/
def invoke (sig : Sig) (target : Expr V .address) : Handler V (Expr V sig.result) sig.params :=
  (sig.withGas .all).invoke target

/-- Calls the method of another contract for what it does. -/
def exec (sig : Sig) (target : Expr V .address) : Handler V Unit sig.params :=
  (sig.withGas .all).exec target

end Sig

/-- Raw STATICCALL. No selector or ABI envelope is added. The returned
bytes belong to this call and survive later calls, even on failure. -/
def staticCall (target : Expr V .address) (data : Expr V .bytes)
    (gas : CallGas := .all) : Code V (Expr V .bool × Expr V .bytes) := do
  let reply ← Code.stmt (Stmt.staticCall (target, data, ()) gas)
  return (.get .here reply, .get (.there .here) reply)

/-- Call with arbitrary input and optional wei. A revert or insufficient
balance returns false. An account without code can succeed. -/
def rawCall (target : Expr V .address) (data : Expr V .bytes)
    (value : Expr V .u256 := .const 0) (gas : CallGas := .all) : Code V (Expr V .bool) :=
  .stmt (.rawCall (target, value, data, ()) gas)

/-- Run trusted implementation code with this account's storage, sender
and value. A failed child returns false. Success includes an empty account.
The implementation must respect the caller's layout and invariants. -/
def delegateCall (target : Expr V .address) (data : Expr V .bytes)
    (gas : CallGas := .all) : Code V (Expr V .bool) :=
  .stmt (.delegateCall (target, data, ()) gas)

/-- Deploy init code, including any constructor arguments. The address
is zero on creation failure. Inputs over 49152 bytes revert the caller. -/
def create (init : Expr V .bytes) (value : Expr V .u256 := .const 0) : Code V (Expr V .address) :=
  .stmt (.create (init, value, ()))

/-- Deploy at the address derived from this contract, the salt and the
init code. Even salt zero uses CREATE2. Failure returns zero, except
that oversized init code reverts the caller. -/
def create2 (init : Expr V .bytes) (salt : Expr V .u256) (value : Expr V .u256 := .const 0) :
    Code V (Expr V .address) :=
  .stmt (.create2 (init, salt, value, ()))

/-- Read the value returned by this implementation's constructor.
The installed contract checks the type and phase of every read. -/
def immutable (result : Operand) : Code V (result.expr V) :=
  match result with
  | ⟨τ, _, .same⟩ => Code.stmt (.immutable τ)

/-- Send ether and observe only the status. No return data is copied. -/
def trySendEther (target : Expr V .address) (amount : Expr V .u256)
    (gas : CallGas := .all) : Code V (Expr V .bool) :=
  .stmt (.transfer target amount gas .flag)

/-- Send ether, propagating a rejection by default. Supplying a local
failure action such as `onFailure := some (Error.revert .TransferFailed)` avoids
copying even a very large revert payload. -/
def sendEther (target : Expr V .address) (amount : Expr V .u256)
    (gas : CallGas := .all) (onFailure : Option (Code V Empty) := none) : Code V Unit :=
  match onFailure with
  | none => .exec (.transfer target amount gas .bubble)
  | some fail => do requireElse (← trySendEther target amount gas) fail

/-- The ether an account holds. -/
def etherOf (account : Expr V .address) : Code V (Expr V .u256) := .stmt (.balance account)

/-- The complete input of the current call. Constructor arguments live in
the deployment image, so constructors see an empty message. -/
def msgData : Code V (Expr V .bytes) := .stmt .calldata

/-- Test for nonempty runtime code. Native precompiles can run without code. -/
def hasCode (account : Expr V .address) : Code V (Expr V .bool) := .stmt (.hasCode account)

/-- What a contract does with ether sent alone, written as code. -/
def Receiver.ofCode (code : Action [] Unit) : Receiver := ⟨code.toUnit, []⟩

namespace Method

/-- The mutability of a method that may write. -/
def writing (payable : Bool) : Mutability := if payable then .payable else .nonpayable

theorem writing_ne_view (payable : Bool) : writing payable ≠ .view := by
  cases payable <;> simp [writing]

/-- A method that returns a value. -/
def returning (name : String) (params : List Ty) (result : Ty)
    (handler : {V : Ty → Type} → Handler V (Expr V result) params)
    (payable : Bool := false) : Method :=
  { name, params, result, mutability := writing payable, body := Handler.toFn handler,
    reads := fun view => absurd view (writing_ne_view payable) }

/-- A method that returns nothing. -/
def procedure (name : String) (params : List Ty)
    (handler : {V : Ty → Type} → Handler V Unit params) (payable : Bool := false) : Method :=
  { name, params, mutability := writing payable, body := Handler.toUnitFn handler,
    reads := fun view => absurd view (writing_ne_view payable) }

/-- A method that returns a value and writes nothing, with the proof of
it, which `view_proof` finds by following the handler's statements. -/
def view (name : String) (params : List Ty) (result : Ty)
    (handler : {V : Ty → Type} → Handler V (Expr V result) params)
    (reads : Mutability.view = .view →
      Fn.All Stmt.ReadOnly (Handler.toFn (V := Ty.denote) handler) := by view_proof) : Method :=
  { name, params, result, mutability := .view, body := Handler.toFn handler, reads }

end Method

namespace Module

/-- The module of some methods. -/
def ofMethods (methods : List Method) : Module := { methods }

/-- The default constructor takes no arguments and has no effects. -/
def noInit : Action [] Unit := pure ()

/-- Deploy with the ABI of the constructor action. A non-unit result is
embedded in the runtime. Explicit root placements follow references
through composition. Unpinned roots get independent ERC-7201 namespaces.
Pass `(layout := .use myLayout)` to provide a checked layout instead. -/
def deployed (m : Module) (name : String) {ctorParams : List Ty} {result : Ty}
    (ctor : Sig.Action ctorParams result := by exact Omegyu.Module.noInit)
    (ctorPayable : Bool := false) (receive : Option Receiver := none)
    (declared : Declared := .inferred)
    (fixed : result.dynamic = false := by decide +kernel)
    (layout : Layout.For (gathered Stmt.touched (Sig.Out.fn result ctor) (entered m.methods receive))
        (gathered Stmt.pins (Sig.Out.fn result ctor) (entered m.methods receive)) :=
      by exact Omegyu.Layout.For.inferred _ _)
    (emits : declared.Emits
      (gathered Stmt.emitted (Sig.Out.fn result ctor) (entered m.methods receive)) := by
      declared_proof)
    (raises : declared.Raises
      (gathered Stmt.raised (Sig.Out.fn result ctor) (entered m.methods receive)) := by
      declared_proof)
    (conforms : Interface.Conform m.interfaces m.methods := by implements_proof)
    (bound : BoundResults (Sig.Out.fn result ctor) m.methods receive := by
      first | decide +kernel | exact of_decide_eq_true rfl)
    (uniform : UniformBodies (Sig.Out.fn result ctor) m.methods receive := by uniform_proof)
    (ownership : Ownership (Sig.Out.fn result ctor) (entered m.methods receive) :=
      by ownership_proof) :
    Contract :=
  { name, ctorParams, ctorPayable, ctorResult := result, fixed, ctor := Sig.Out.fn result ctor,
    layout := layout.layout, methods := m.methods, receive, ownership, placed := layout.placed,
    declared, emits, raises, interfaces := m.interfaces, conforms, bound, uniform }

end Module
end Omegyu
