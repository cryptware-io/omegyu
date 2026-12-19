import Lean.Meta.Tactic.Simp
import Omegyu.Attr
import Omegyu.Dsl.Notation
import Omegyu.Dsl.Parts
import Omegyu.Logic.Result
import Omegyu.Logic.Storage

/-!
# What code computes

`simp only [evm_simp]` turns the run of a statement written in the notation
into a Lean term over the context and the state: reads and writes of
`State`, tests of the conditions the code checks, and the failures it ends
with.  A proof names the definitions of its contract beside `evm_simp`.

The lemmas are the definitions of the notation, the equations of the
semantics and the laws of storage.  They assume nothing.
-/

namespace Omegyu

variable {V : Ty → Type} {ι : Operand}

attribute [evm_simp] Code.pure_apply Code.bind_apply

@[evm_simp] theorem Code.block_expr (m : Code V ι (Expr V τ)) :
    m.block = Code.stmt m.toStmt := rfl

@[evm_simp] theorem Code.block_unit (m : Code V ι Unit) :
    m.block = Code.exec m.toUnit := rfl

namespace Expr

@[evm_simp] theorem literal_def {α : Type} {τ : Ty} [Value α τ]
    (x : α) :
    @literal V α τ _ (fun V => Expr V τ) ⟨.same⟩ x = Expr.const (toVal x) := rfl

@[evm_simp] theorem fst_def (p : Expr V (.tuple [a, b])) :
    p.fst = p.get .here := rfl

@[evm_simp] theorem snd_def (p : Expr V (.tuple [a, b])) :
    p.snd = p.get (.there .here) := rfl

@[evm_simp] theorem append_def (a b : Expr V .bytes) :
    a ++ b = .bin .concat a b := rfl

@[evm_simp] theorem add_def (a b : Expr V (.uint n)) : a + b = .bin .add a b := rfl
@[evm_simp] theorem sub_def (a b : Expr V (.uint n)) : a - b = .bin .sub a b := rfl
@[evm_simp] theorem mul_def (a b : Expr V (.uint n)) : a * b = .bin .mul a b := rfl
@[evm_simp] theorem div_def (a b : Expr V (.uint n)) : a / b = .bin .div a b := rfl
@[evm_simp] theorem mod_def (a b : Expr V (.uint n)) : a % b = .bin .mod a b := rfl
@[evm_simp] theorem and_def (a b : Expr V (.uint n)) : a &&& b = .bin .bitAnd a b := rfl
@[evm_simp] theorem or_def (a b : Expr V (.uint n)) : a ||| b = .bin .bitOr a b := rfl
@[evm_simp] theorem xor_def (a b : Expr V (.uint n)) : a ^^^ b = .bin .bitXor a b := rfl
@[evm_simp] theorem shl_def (a b : Expr V (.uint n)) : a <<< b = .bin .shl a b := rfl
@[evm_simp] theorem shr_def (a b : Expr V (.uint n)) : a >>> b = .bin .shr a b := rfl
@[evm_simp] theorem complement_def (a : Expr V (.uint n)) :
    ~~~a = .un (.complement (.uint n)) a := rfl

@[evm_simp] theorem ofNat_uint {b : Nat} (k : Nat) [Width n b] [Positive (2 ^ b - k)] :
    (OfNat.ofNat k : Expr V (.uint n)) = .const (BitVec.ofNat n.val k) := rfl

@[evm_simp] theorem ofNat_fixed {n : Fin 33} {b : Nat} (k : Nat) [Width n b]
    [Positive (2 ^ (8 * b) - k)] :
    (OfNat.ofNat k : Expr V (.fixed n)) = .const (BitVec.ofNat (8 * n.val) k) := rfl

@[evm_simp] theorem ofNat_address (k : Nat) [Positive (2 ^ 160 - k)] :
    (OfNat.ofNat k : Expr V .address) = .const (BitVec.ofNat 160 k) := rfl

@[evm_simp] theorem coe_bool (b : Bool) : ((b : Expr V .bool)) = .const b := rfl

@[evm_simp] theorem wide_add_def (a b : Expr V (.wide k)) : a + b = .bin (.wide .add) a b := rfl
@[evm_simp] theorem wide_sub_def (a b : Expr V (.wide k)) : a - b = .bin (.wide .sub) a b := rfl
@[evm_simp] theorem wide_mul_def (a b : Expr V (.wide k)) : a * b = .bin (.wide .mul) a b := rfl
@[evm_simp] theorem wide_div_def (a b : Expr V (.wide k)) : a / b = .bin (.wide .div) a b := rfl
@[evm_simp] theorem wide_mod_def (a b : Expr V (.wide k)) : a % b = .bin (.wide .mod) a b := rfl

@[evm_simp] theorem ofNat_wide (n : Nat) [WideFits k n] :
    (OfNat.ofNat n : Expr V (.wide k)) = .const (BitVec.ofNat _ n) := rfl

@[evm_simp] theorem int_add_def (a b : Expr V (.int n)) : a + b = .bin (.signed .add) a b := rfl
@[evm_simp] theorem int_sub_def (a b : Expr V (.int n)) : a - b = .bin (.signed .sub) a b := rfl
@[evm_simp] theorem int_mul_def (a b : Expr V (.int n)) : a * b = .bin (.signed .mul) a b := rfl
@[evm_simp] theorem int_div_def (a b : Expr V (.int n)) : a / b = .bin (.signed .div) a b := rfl
@[evm_simp] theorem int_mod_def (a b : Expr V (.int n)) : a % b = .bin (.signed .mod) a b := rfl
@[evm_simp] theorem int_neg_def (a : Expr V (.int n)) : -a = a.negate := rfl

@[evm_simp] theorem ofNat_int {b : Nat} (k : Nat) [Width n b] [Positive (2 ^ (b - 1) - k)] :
    (OfNat.ofNat k : Expr V (.int n)) = .const (BitVec.ofNat n.val k) := rfl

@[evm_simp] theorem negNumeral_def {b : Nat} (k : Nat) [Width n b]
    [Positive (2 ^ (b - 1) + 1 - k)] :
    (Expr.negNumeral k : Expr V (.int n)) = .const (-(BitVec.ofNat n.val k)) := rfl

end Expr

namespace Ty

@[evm_simp] theorem encode_u256 (v : U256) : Ty.u256.encode v = [v] :=
  congrArg (· :: []) (BitVec.setWidth_eq v)

@[evm_simp] theorem encode_unit (v : Unit) : Ty.unit.encode v = [] := rfl

end Ty

/-- Static arguments are carried as their words in order. -/
theorem Args.encoded_static {τs : List Ty} (xs : Args Ty.denote τs) (c : Context)
    (static : Values.dynamic τs = false) : xs.encoded c = xs.eval c := by
  simp [Args.encoded, static]

open Lean Meta in
/-- `Args.encoded_static`, where the types compute to static ones.  A
procedure and not a lemma, because the types are named by a declaration,
such as an error's parameters, that a rewrite would not look through. -/
simproc [evm_simp] encodedStatic (Args.encoded _ _) := fun e => do
  let_expr Args.encoded τs xs c := e | return .continue
  let dynamic := mkApp (mkConst ``Values.dynamic) τs
  unless ← withDefault (isDefEq dynamic (mkConst ``Bool.false)) do return .continue
  let static ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.false))
    (← mkEq dynamic (mkConst ``Bool.false))
  return .visit {
    expr := mkApp3 (mkConst ``Args.eval) τs xs c
    proof? := some (mkApp4 (mkConst ``Args.encoded_static) τs xs c static) }

open Lean Meta in
/-- A function of the language at parameters that compute to a list: the
application `e` of `arity` arguments, of which the one at `index` is the
parameters.  A procedure and not a lemma, because a part names its
constructor's parameters as operands, `[Address, U256].map Operand.ty`,
which the equations of `Fn.apply`, `Fn.map` and `Fn.invoke` would not look
through.  It replaces the list by its head and tail, which are the same
list by computation. -/
def Fn.computed (arity index : Nat) (e : Lean.Expr) : MetaM Simp.DStep := do
  let args := e.getAppArgs
  unless args.size == arity do return .continue
  let params := args[index]!
  if params.isAppOf ``List.cons || params.isAppOf ``List.nil then return .continue
  let computed ← whnfD params
  unless computed.isAppOf ``List.cons || computed.isAppOf ``List.nil do return .continue
  return .visit (mkAppN e.getAppFn (args.set! index computed))

dsimproc [evm_simp] applyComputed (Fn.apply _ _) := fun e => Fn.computed 5 2 e
dsimproc [evm_simp] mapComputed (Fn.map _ _) := fun e => Fn.computed 8 6 e
dsimproc [evm_simp] invokeComputed (Fn.invoke _ _) := fun e => Fn.computed 6 3 e

/-- Two parts side by side, as the part they make. -/
@[evm_simp] theorem Part.append_def {ι κ both : Operand} {as bs out : List Operand}
    [Operand.Beside ι κ both] [Part.Chain as bs out] (a : Part as ι) (b : Part bs κ) :
    a ++ b = Part.append a b := rfl

namespace Std.Packing

@[evm_simp] theorem Cell.load_raw {t : Ty} (r : Cell V (.raw t)) :
    r.load (ι := ι) = Ref.load (τ := t) r := rfl

@[evm_simp] theorem Cell.set_raw {t : Ty} (r : Cell V (.raw t)) (e : Expr V t) :
    r.set (ι := ι) e = Ref.set r e := rfl

end Std.Packing

attribute [evm_simp]
  -- The notation.
  Code.toStmt Code.toUnit Code.stmt Code.exec val Ref.load Ref.set revertWith requireElse
  panicWith immutable Std.Packing.StoredCell.load ReadAs.load AsExpr.exact Expression.exact
  Operand.Named.named Operand.NamedAt.named
  emitEvent branch whenever forRange Ref.get Ref.root Ref.fst Ref.snd Ref.count Ref.item
  Ref.tag Ref.alt Expr.cases Arms.dispatch Arms.run Arms.get
  -- The stores of Lean types, each the reference it is.
  StoragePlan.select StoragePlan.resolved StoragePlan.bind StoragePlan.accept StoragePlan.lift
  StorageSelection.data StorageData.store
  Std.Packing.Whole.data
  Keyed.get Keyed.ref Keyed.mapping Storable.store Storable.value Storable.map Storable.list
  Storable.array Store.root Store.named Root.of Root.named Named.name Ref.as
  Ty.of Ref.toPlace
  Handler.toFn Handler.toUnitFn
  -- A part's constructor, as the code its author wrote: alone, with its
  -- arguments from others and beside another part.
  Action.Signed.fn Module.behind Part.once Part.on Part.append Fn.invoke Fn.map
  Operand.Arrows.fn Operand.Inputs.args Part.Chain.chain Operand.Beside.join
  Method.returning Method.procedure Method.view
  Sig.invoke Sig.exec Sig.paying Sig.withGas Sig.Options.invoke Sig.Options.exec
  rawCall staticCall delegateCall
  create create2 Stmt.createResult sendEther trySendEther CallStatus.finish etherOf
  Handler.ofArgs Code.discard received Ether.eval State.calling Sig.view
  Expr.le Expr.lt Expr.eq Expr.ne Expr.not caller self callvalue timestamp
  blockNumber chainId coinbase prevRandao gasLimit baseFee blobBaseFee gasPrice blockHash blobHash
  Expr.wideLt Expr.wideLe Expr.widen Expr.low Expr.narrow Expr.resize
  Expr.signedLt Expr.signedLe Expr.negate Expr.toInt Expr.toUint Expr.checkedInt Expr.checkedUint
  Integral.integer
  -- The semantics.
  Stmt.run Stmt.rawResult Stmt.delegateResult Expr.eval EnvVar.eval EnvHash.eval UnOp.eval BinOp.eval
  WideOp.eval SignedOp.eval Args.eval Args.values
  Path.eval iterate Fn.apply Integer.toInt Integer.ofInt Integer.holds Integer.exact
  Method.call Stmt.indexed Ref.protect Path.protect
  -- The places a law reads.
  State.get State.set Place.get Place.fst Place.snd Place.count Place.item Root.ref
  Place.tag Place.alt Place.altAt
  Root.place
  -- The lists of keys and arguments.
  bind_assoc List.nil_append List.cons_append List.append_nil List.append_assoc

/-- A sealed action succeeds as the action does. -/
theorem Code.block_ok {m : Code Ty.denote ι Unit} {c : Context} {s post : State}
    (ok : m.block.toUnit.run c s = .ok ((), post)) : m.toUnit.run c s = .ok ((), post) := by
  simp only [evm_simp] at ok
  obtain ⟨⟨⟨⟩, final⟩, done, same⟩ := ok
  cases same
  exact done

end Omegyu
