import Lean.Elab.BuiltinDo.If
import Lean.Elab.BuiltinDo.Misc
import Omegyu.Dsl.Code
import Omegyu.Dsl.Deriving

/-!
# Notation for contract code

Lean's arithmetic notation builds checked arithmetic, numerals are
constants, `f[k]` is the place a mapping holds for a key, and a few forms of
`do` notation, in scope under `open Omegyu.Dsl`, read as Solidity does:

    require amount ≤ balance else Error.revert (.Insufficient balance amount)
    s.balances[to] += amount
    Event.emit (.Transfer sender to amount)

`Event.emit` and `Error.revert` are written by `deriving Events` and
`deriving Errors`; `.Transfer` is Lean's constructor notation for the
event in code. Comparisons, Boolean operators and `if` use Lean semantics
for Lean operands and build contract code for EVM operands.
-/

namespace Omegyu

variable {V : Ty → Type}

/-- Which integer type a type is, found by instance search, so that a
conversion is written once for every pair of integer types. -/
class Integral (τ : Ty) where
  integer : Integer τ

instance : Integral (.uint n) := ⟨.uint n⟩
instance : Integral (.int n) := ⟨.int n⟩
instance : Integral (.wide k) := ⟨.wide k⟩

namespace Expr

def lt (x y : Expr V (.uint n)) : Expr V .bool := .bin .lt x y
def le (x y : Expr V (.uint n)) : Expr V .bool := .bin .le x y
def eq (x y : Expr V τ) : Expr V .bool := .bin .eq x y
def not (x : Expr V .bool) : Expr V .bool := .un .not x
def ne (x y : Expr V τ) : Expr V .bool := not (eq x y)

/-- The number of bytes of a byte string. -/
def length (x : Expr V .bytes) : Expr V .u256 := .un .length x
/-- The Keccak-256 hash of a byte string. -/
def keccak (x : Expr V .bytes) : Expr V .bytes32 := .un .keccak x
/-- Move between equal-width byte strings and integers. -/
def asFixed (n : Fin 33) (x : Expr V (.uint (Ty.fixedBits n))) : Expr V (.fixed n) :=
  .un (.uintToFixed n rfl) x

def asUint {n : Fin 33} (x : Expr V (.fixed n)) : Expr V (.uint (Ty.fixedBits n)) :=
  .un (.fixedToUint n rfl) x

def asBytes32 (x : Expr V .u256) : Expr V .bytes32 := .un (.uintToFixed 32 rfl) x
def asWord (x : Expr V .bytes32) : Expr V .u256 := .un (.fixedToUint 32 rfl) x
/-- Network byte order at the exact width of the integer. -/
def packBE (x : Expr V (.uint n))
    (whole : n.val % 8 = 0 := by
      derived first
        | decide
        | refuse "`packBE` packs whole bytes. Use an integer whose width is a multiple of \
            8 bits.") : Expr V .bytes :=
  .un (.packBE whole) x
/-- Word at a zero-based word index. Right-pads the last partial word
with zeros and panics for an absent word. -/
def chunk (x : Expr V .bytes) (i : Expr V .u256) : Expr V .u256 := .bin .chunk x i
/-- A string's bytes. -/
def toBytes (x : Expr V .string) : Expr V .bytes := .un .stringToBytes x
/-- Bytes as a string. -/
def toText (x : Expr V .bytes) : Expr V .string := .un .bytesToString x

/-- The number of values of an array. -/
def count (xs : Expr V (.array τ)) : Expr V .u256 := .un .count xs
/-- The value of an array at an index; fails beyond the last, as Solidity
does. -/
def item (xs : Expr V (.array τ)) (i : Expr V .u256) : Expr V τ := .bin .item xs i
/-- An array with one more value after its last. -/
def push (xs : Expr V (.array τ)) (x : Expr V τ) : Expr V (.array τ) := .bin .snoc xs x

/-- The value of a fixed array at an index; fails from its count on, as
Solidity does.  An index known now is checked when the contract is
compiled and costs nothing. -/
def index (xs : Expr V (.vector τ n p)) (i : Expr V .u256) : Expr V τ := .bin .index xs i
/-- A fixed array's values as an array. -/
def toArray (xs : Expr V (.vector τ n p)) : Expr V (.array τ) := .un .toArray xs
/-- An array as a fixed array of `n` values; fails unless it has `n`. -/
def toVector (n : Nat) (xs : Expr V (.array τ)) (p : 0 < n := by decide) :
    Expr V (.vector τ n p) :=
  .un .ofArray xs

/-- The expression for a host value keeps its source name for projections. -/
def literal (V : Ty → Type) {α : Type} {τ : Ty} [Value α τ] {E} [e : AsExpr α τ E]
    (x : α) : E V :=
  match e.exact with
  | .same => .const (toVal x)

/-- Project an unnamed pair, including a method's two return values. -/
abbrev fst (p : Expr V (.tuple [a, b])) : Expr V a := .get .here p

abbrev snd (p : Expr V (.tuple [a, b])) : Expr V b := .get (.there .here) p

/-- The tuple of some values. -/
def tupleOf : {τs : List Ty} → Args V τs → Expr V (.tuple τs)
  | [], () => .const ()
  | _ :: _, (x, xs) => .cons x (tupleOf xs)

end Expr

/-- The canonical ABI tuple, without a selector. -/
def abiEncode {ts : List Ty} (args : Args V ts) : Expr V .bytes :=
  .un .abiEncode (.tupleOf args)

/-- Typed calldata for a proxy initializer or another deferred call. -/
def Sig.calldata (sig : Sig) (args : Args V sig.params) : Expr V .bytes :=
  .bin .concat (.const ((selector sig.name sig.params).toBytes.extract 28 32).data.toList)
    (abiEncode args)

namespace Expr

def wideLt (x y : Expr V (.wide k)) : Expr V .bool := .bin (.wide .lt) x y
def wideLe (x y : Expr V (.wide k)) : Expr V .bool := .bin (.wide .le) x y
def signedLt (x y : Expr V (.int n)) : Expr V .bool := .bin (.signed .lt) x y
def signedLe (x y : Expr V (.int n)) : Expr V .bool := .bin (.signed .le) x y

/-- A signed integer negated, failing with an overflow at the least, as
Solidity's `-x`: a constant other than the least is negated here.  `-k`
for a numeral `k` is `negNumeral` instead, so that `-128` is the least
`int8`. -/
def negate : Expr V (.int n) → Expr V (.int n)
  | .const v => if v = BitVec.intMin n.val then .un .neg (.const v) else .const (-v)
  | x => .un .neg x

/-- An integer in the integer type the context asks for, modulo its width,
as Solidity's explicit conversion has it: the low bits, or the integer
sign-extended, or extended with zeros. -/
def resize [s : Integral τ] [t : Integral σ] (x : Expr V τ) : Expr V σ :=
  .un (.cast s.integer t.integer) x
/-- An integer in the integer type the context asks for, failing with an
overflow when that type does not hold it. -/
def narrow [s : Integral τ] [t : Integral σ] (x : Expr V τ) : Expr V σ :=
  .un (.fit s.integer t.integer) x
/-- An unsigned integer read as a signed one of its width, and the reverse:
the same bits. -/
def toInt (x : Expr V (.uint n)) : Expr V (.int n) := .un (.cast (.uint n) (.int n)) x
def toUint (x : Expr V (.int n)) : Expr V (.uint n) := .un (.cast (.int n) (.uint n)) x
/-- An unsigned integer as a signed one of its width, failing with an
overflow above the greatest. -/
def checkedInt (x : Expr V (.uint n)) : Expr V (.int n) := .un (.fit (.uint n) (.int n)) x
/-- A signed integer as an unsigned one of its width, failing with an
overflow when it is negative. -/
def checkedUint (x : Expr V (.int n)) : Expr V (.uint n) := .un (.fit (.int n) (.uint n)) x
/-- An integer in a wide type. -/
def widen (x : Expr V (.uint n)) : Expr V (.wide k) := .un (.cast (.uint n) (.wide k)) x
/-- The low 256 bits of a wide integer. -/
def low (x : Expr V (.wide k)) : Expr V .u256 := .un (.cast (.wide k) (.uint _)) x

end Expr

/-- Recover the actual size from a concrete bit or byte width. Lean indexes
a numeral and an explicit `Fin.mk` separately during instance search. -/
class Width {limit : Nat} (n : Fin limit) (size : outParam Nat) : Prop where
  exact : n.val = size

instance {limit size : Nat} {h : size < limit} : Width ⟨size, h⟩ size := ⟨rfl⟩

open Lean Elab Command in
run_cmd for limit in [33, 257] do
  for i in List.range limit do
    let name := if limit == 257 then s!"width{i}" else s!"bytesWidth{i}"
    elabCommand (← `(instance $(mkIdent (.mkSimple name)):ident :
      Width ($(quote i) : Fin $(quote limit)) $(quote i) := ⟨rfl⟩))

/-- A numeral fits if subtracting it from the exclusive bound is positive. -/
class Positive (n : Nat) : Prop where
  positive : 0 < n

instance (m : Nat) : Positive (m + 1) := ⟨Nat.zero_lt_succ m⟩

/-- A number below `2 ^ (256 * (extra + 2))`, as a value of `wide extra`
is, each limb's bound evaluated alone, since Lean warns of a larger power
than `2 ^ 256`. -/
class WideFits (extra k : Nat) : Prop

instance [Positive (2 ^ 256 - k / 2 ^ 256)] : WideFits 0 k := ⟨⟩
instance [WideFits m (k / 2 ^ 256)] : WideFits (m + 1) k := ⟨⟩

/-- A string constant, as its UTF-8 bytes. -/
def text (s : String) : Expr V .string := .const s.toUTF8.toList

/-- A constant byte string. -/
def raw (bytes : List UInt8) : Expr V .bytes := .const bytes

instance : Coe String (Expr V .string) := ⟨text⟩
instance : Append (Expr V .bytes) := ⟨.bin .concat⟩

instance : Add (Expr V (.uint n)) := ⟨.bin .add⟩
instance : Sub (Expr V (.uint n)) := ⟨.bin .sub⟩
instance : Mul (Expr V (.uint n)) := ⟨.bin .mul⟩
instance : Div (Expr V (.uint n)) := ⟨.bin .div⟩
instance : Mod (Expr V (.uint n)) := ⟨.bin .mod⟩
instance : AndOp (Expr V (.uint n)) := ⟨.bin .bitAnd⟩
instance : OrOp (Expr V (.uint n)) := ⟨.bin .bitOr⟩
instance : XorOp (Expr V (.uint n)) := ⟨.bin .bitXor⟩
instance : ShiftLeft (Expr V (.uint n)) := ⟨.bin .shl⟩
instance : ShiftRight (Expr V (.uint n)) := ⟨.bin .shr⟩
instance : Complement (Expr V (.uint n)) := ⟨.un (.complement (.uint n))⟩

/-- A numeral of an unsigned type, below `2 ^ n`: a larger one is refused
where it is written, as Solidity refuses a literal that does not fit. -/
instance [Width n b] [Positive (2 ^ b - k)] : OfNat (Expr V (.uint n)) k :=
  ⟨.const (BitVec.ofNat n.val k)⟩

/-- A fixed byte string represented by a numeric literal, checked at its
exact byte width, including the leading zeroes. -/
instance {n : Fin 33} [Width n b] [Positive (2 ^ (8 * b) - k)] :
    OfNat (Expr V (.fixed n)) k := ⟨.const (BitVec.ofNat _ k)⟩

/-- An address numeral, below `2 ^ 160`. -/
instance [Positive (2 ^ 160 - k)] : OfNat (Expr V .address) k := ⟨.const (BitVec.ofNat 160 k)⟩

instance : Add (Expr V (.wide k)) := ⟨.bin (.wide .add)⟩
instance : Sub (Expr V (.wide k)) := ⟨.bin (.wide .sub)⟩
instance : Mul (Expr V (.wide k)) := ⟨.bin (.wide .mul)⟩
instance : Div (Expr V (.wide k)) := ⟨.bin (.wide .div)⟩
instance : Mod (Expr V (.wide k)) := ⟨.bin (.wide .mod)⟩
instance : AndOp (Expr V (.wide k)) := ⟨.bin (.wide .bitAnd)⟩
instance : OrOp (Expr V (.wide k)) := ⟨.bin (.wide .bitOr)⟩
instance : XorOp (Expr V (.wide k)) := ⟨.bin (.wide .bitXor)⟩
/-- A wide integer shifts by a word. -/
instance : HShiftLeft (Expr V (.wide k)) (Expr V .u256) (Expr V (.wide k)) :=
  ⟨.bin (.wide .shl)⟩
instance : HShiftRight (Expr V (.wide k)) (Expr V .u256) (Expr V (.wide k)) :=
  ⟨.bin (.wide .shr)⟩
instance : Complement (Expr V (.wide k)) := ⟨.un (.complement (.wide k))⟩
/-- A numeral of a wide type, below `2 ^ (256 * (k + 2))`. -/
instance [WideFits k n] : OfNat (Expr V (.wide k)) n :=
  ⟨.const (BitVec.ofNat _ n)⟩

instance : Add (Expr V (.int n)) := ⟨.bin (.signed .add)⟩
instance : Sub (Expr V (.int n)) := ⟨.bin (.signed .sub)⟩
instance : Mul (Expr V (.int n)) := ⟨.bin (.signed .mul)⟩
instance : Div (Expr V (.int n)) := ⟨.bin (.signed .div)⟩
instance : Mod (Expr V (.int n)) := ⟨.bin (.signed .mod)⟩
instance : Neg (Expr V (.int n)) := ⟨Expr.negate⟩
instance : AndOp (Expr V (.int n)) := ⟨.bin (.signed .bitAnd)⟩
instance : OrOp (Expr V (.int n)) := ⟨.bin (.signed .bitOr)⟩
instance : XorOp (Expr V (.int n)) := ⟨.bin (.signed .bitXor)⟩
/-- A signed integer shifts by a word. -/
instance : HShiftLeft (Expr V (.int n)) (Expr V .u256) (Expr V (.int n)) :=
  ⟨.bin (.signed .shl)⟩
instance : HShiftRight (Expr V (.int n)) (Expr V .u256) (Expr V (.int n)) :=
  ⟨.bin (.signed .shr)⟩
instance : Complement (Expr V (.int n)) := ⟨.un (.complement (.int n))⟩
/-- A numeral of a signed type, below `2 ^ (n - 1)`; `-k` is
`Expr.negNumeral k`. -/
instance [Width n b] [Positive (2 ^ (b - 1) - k)] : OfNat (Expr V (.int n)) k :=
  ⟨.const (BitVec.ofNat n.val k)⟩

/-- `-k` for a numeral `k` at a signed type: the constant, at least the
least value, `-2 ^ (n - 1)`. -/
def Expr.negNumeral {n : Fin 257} {b : Nat} (k : Nat) [Width n b]
    [Positive (2 ^ (b - 1) + 1 - k)] : Expr V (.int n) :=
  .const (-(BitVec.ofNat n.val k))

/-- `-k` for a numeral `k`, elaborated at the type it is expected at. -/
syntax:max (name := negNumeralStx) "neg_numeral% " num : term
/-- `-(-k)` for a numeral `k`, elaborated at the type it is expected at. -/
syntax:max (name := negNegNumeralStx) "neg_neg_numeral% " num : term

macro_rules
  | `(-$n:num) => `(neg_numeral% $n)
  | `(-(-$n:num)) => `(neg_neg_numeral% $n)

open Lean Elab Term Meta in
/-- At a signed type of the language, `-k` is `Expr.negNumeral k`, and
`-(-k)` is the numeral `k`, so that the type refuses it as it refuses `k`:
Solidity evaluates a literal before it fits it to a type.  Elsewhere both
are Lean's. -/
@[term_elab negNumeralStx, term_elab negNegNumeralStx]
def elabNegNumeral : TermElab := fun stx expected? => do
  let (twice, n) ← match stx with
    | `(neg_numeral% $n) => pure (false, n)
    | `(neg_neg_numeral% $n) => pure (true, n)
    | _ => throwUnsupportedSyntax
  tryPostponeIfNoneOrMVar expected?
  if let some e := expected? then
    let e ← whnfR (← instantiateMVars e)
    if e.isAppOfArity ``Expr 2 then
      if (← whnfR (e.getArg! 1)).isAppOfArity ``Ty.int 1 then
        let literal : Term ← if twice then pure ⟨n.raw⟩ else `(Expr.negNumeral $n)
        return ← elabTerm literal expected?
  let lean ← if twice then `(unop% Neg.neg (unop% Neg.neg $n)) else `(unop% Neg.neg $n)
  elabTerm lean expected?
instance : Coe Bool (Expr V .bool) := ⟨fun b => .const b⟩

/-- The account that called. -/
def caller : Expr V .address := .env .caller
/-- The contract's own address. -/
def self : Expr V .address := .env .self
/-- The ether sent with the call. -/
def callvalue : Expr V .u256 := .env .callvalue
/-- The time of the block. -/
def timestamp : Expr V .u256 := .env .timestamp
/-- The height of the block. -/
def blockNumber : Expr V .u256 := .env .blockNumber
/-- The chain identifier. -/
def chainId : Expr V .u256 := .env .chainId
/-- The address receiving the block's priority fees. -/
def coinbase : Expr V .address := .env .coinbase
/-- The randomness value of the block. -/
def prevRandao : Expr V .u256 := .env .prevRandao
/-- The gas limit of the block. -/
def gasLimit : Expr V .u256 := .env .gasLimit
/-- The block's base fee per unit of gas. -/
def baseFee : Expr V .u256 := .env .baseFee
/-- The block's base fee per unit of blob gas. -/
def blobBaseFee : Expr V .u256 := .env .blobBaseFee
/-- The effective price per unit of gas in this transaction. -/
def gasPrice : Expr V .u256 := .env .gasPrice
/-- The hash at an absolute block height, zero outside the previous 256 blocks. -/
def blockHash (height : Expr V .u256) : Expr V .bytes32 := .envHash .block height
/-- A versioned hash in this transaction, zero outside its blob list. -/
def blobHash (index : Expr V .u256) : Expr V .bytes32 := .envHash .blob index

namespace Dsl

/-- `m[k]` on a mapping in storage is the place the key maps to: a
mapping's shape gives the place of the structure, a Lean function's
mapping (`Store V (κ → β)`) the store of the `β` there.  The notation is
Lean's indexing, which goes on meaning what it did wherever this reading
does not apply. -/
scoped macro:max m:term:max noWs "[" key:term "]" : term => `(Keyed.get $m $key)

instance : Keyed (Expr V (.array τ)) (Expr V .u256) (Expr V τ) := ⟨Expr.item⟩

instance : Keyed (Expr V (.vector τ n p)) (Expr V .u256) (Expr V τ) := ⟨Expr.index⟩

/-- Join both effects before continuing with the rest of the block. -/
@[evm_simp] def branchUnit {ι : Operand} (b : Expr V .bool) (t e : Code V ι Unit) :
    Code V ι Unit :=
  .exec (.ite b t.toUnit e.toUnit)

open Lean PrettyPrinter Delaborator SubExpr in
/-- Display the source expression family of a known operand. Leave
abstract operands and explicit proof terms to the ordinary printer. -/
@[scoped delab app.Omegyu.Operand.expr]
def delabOperandExpr : Delab := do
  let opts ← getOptions
  guard (getPPNotation opts && !getPPExplicit opts)
  let e ← getExpr
  guard (e.isAppOfArity ``Omegyu.Operand.expr 2)
  let op := e.appFn!.appArg!
  guard (op.isAppOfArity ``Omegyu.Operand.mk 5)
  let expr := op.getAppArgs[1]!.beta #[e.appArg!]
  withTheReader Lean.SubExpr (fun p => { p with expr }) Delaborator.delab

open Lean PrettyPrinter Delaborator SubExpr in
/-- Display the operand of a source type by that type's name, as its
author wrote it: `Terms` and not the wire type with its alias. -/
@[scoped delab app.Omegyu.Operand.mk]
def delabOperand : Delab := do
  let opts ← getOptions
  guard (getPPNotation opts && !getPPExplicit opts)
  let e ← getExpr
  guard (e.isAppOfArity ``Omegyu.Operand.mk 5)
  let args := e.getAppArgs
  guard (args[2]!.isAppOf ``Omegyu.AsExpr.exact)
  withTheReader Lean.SubExpr (fun p => { p with expr := args[3]! }) Delaborator.delab

open Lean PrettyPrinter Delaborator SubExpr in
/-- Display the type of an action as itself. The signature beside it is
there for Lean to read back. -/
@[scoped delab app.Omegyu.Action.Signed]
def delabSigned : Delab := do
  let opts ← getOptions
  guard (getPPNotation opts && !getPPExplicit opts)
  guard ((← getExpr).isAppOfArity ``Omegyu.Action.Signed 9)
  withNaryArg 1 delab

open Lean PrettyPrinter Delaborator SubExpr in
/-- Display a member of an operand that is still a variable by its name:
`ι.expr` and not `ι.2`. -/
@[scoped delab proj]
def delabOperandMember : Delab := do
  let .proj ``Omegyu.Operand index _ ← getExpr | failure
  let some field := #[`ty, `expr, `valid, `host, `value][index]? | failure
  let operand ← withProj delab
  `($operand.$(mkIdent field))

/-- Resolve Boolean operators by their operands. The result type alone
cannot distinguish a Lean configuration flag from an EVM comparison. -/
scoped syntax (name := chooseOp) "chooseOp% " term:max term:max "[" term,* "]" term:max* : term

open Lean Elab Term Meta in
@[term_elab chooseOp]
def elabChooseOp : TermElab := fun stx expected? => do
  let `(chooseOp% $host $runtime [$xs,*] $args*) := stx | throwUnsupportedSyntax
  let evm ← xs.getElems.anyM fun x => do
    let ty ← whnfR (← instantiateMVars (← inferType (← elabTerm x none)))
    return ty.isAppOfArity ``Omegyu.Expr 2
  let op ← if !evm then pure host else do
    if args.isEmpty then pure runtime else do
      let some expected := expected? | pure runtime
      let ty ← whnfR (← instantiateMVars expected)
      if ty.isAppOfArity ``Omegyu.Code 3 then
        let result ← whnfR ty.appArg!
        if result.isConstOf ``Unit || result.isConstOf ``PUnit then `(branchUnit)
        else `(branch)
      else pure runtime
  let operands := xs.getElems
  elabTerm (← `($op $operands* $args*)) expected?

-- Like Lean's `if`, elaborate each condition once and wait for its type.
-- Lean's `do` elaborator delegates to this same term after handling returns.
open Lean in
scoped macro_rules
  | `(if $c then $t else $e) => do
    let m ← withRef c `(?x)
    `(let_mvar% ?x := $c; wait_if_type_mvar% ?x; chooseOp% ite Expr.ite [$m] ($t) ($e))
  | `(!$x) => do
    let m ← withRef x `(?x)
    `(let_mvar% ?x := $x; wait_if_type_mvar% ?x; chooseOp% not Expr.not [$m])

open Lean in
private def booleanOp (host runtime x y : Term) : MacroM Syntax := do
  let a ← withRef x `(?x)
  let b ← withRef y `(?y)
  `(let_mvar% ?x := $x; let_mvar% ?y := $y;
    wait_if_type_mvar% ?x; wait_if_type_mvar% ?y; chooseOp% $host $runtime [$a, $b])

open Lean in
scoped macro_rules
  | `($x && $y) => do booleanOp (← `(and)) (← `(Expr.and)) x y
  | `($x || $y) => do booleanOp (← `(or)) (← `(Expr.or)) x y

open Lean in
private def compared (word wide signed : Name) (a b : Term) : MacroM Term := do
  let f : Term := ⟨mkNode choiceKind #[mkCIdent word, mkCIdent wide, mkCIdent signed]⟩
  `($f $a $b)

-- Preserve Lean's coercion rules on host comparisons. Runtime comparisons
-- also use the other operand to infer a literal's type, as in `0 < amount`.
open Lean in
private def choices (host runtime : Term) : MacroM Syntax :=
  pure (mkNode choiceKind #[host, runtime])

open Lean in
scoped macro_rules
  | `($x == $y) => do
    choices (← `(binrel_no_prop% BEq.beq $x $y)) (← `(Expr.eq $x $y))
  | `($x != $y) => do
    choices (← `(binrel_no_prop% bne $x $y)) (← `(Expr.ne $x $y))
  | `($x < $y) => do
    choices (← `(binrel% LT.lt $x $y))
      (← compared ``Expr.lt ``Expr.wideLt ``Expr.signedLt x y)
  | `($x > $y) => do
    choices (← `(binrel% GT.gt $x $y))
      (← compared ``Expr.lt ``Expr.wideLt ``Expr.signedLt y x)
  | `($x ≤ $y) => do
    choices (← `(binrel% LE.le $x $y))
      (← compared ``Expr.le ``Expr.wideLe ``Expr.signedLe x y)
  | `($x ≥ $y) => do
    choices (← `(binrel% GE.ge $x $y))
      (← compared ``Expr.le ``Expr.wideLe ``Expr.signedLe y x)

open Lean Elab Do in
/-- Join regular paths before elaborating the rest of an action. Lean's
normal continuation handles early exits and assignments to local variables. -/
@[scoped doElem_elab Lean.Parser.Term.doIf]
def elabIfAction : DoElab := fun stx dec => do
  unless (← read).monadInfo.m.isAppOfArity ``Omegyu.Code 2 do throwUnsupportedSyntax
  if dec.kind matches .duplicable then throwUnsupportedSyntax
  let info ← inferControlInfoElem stx
  if info.returnsEarly || info.breaks || info.continues || !info.reassigns.isEmpty then
    throwUnsupportedSyntax
  let action ← withDoBlockResultType dec.resultType do
    elabDoIf stx (← DoElemCont.mkPure dec.resultType)
  dec.mkBindUnlessPure action

/-- Embed named constants using the same type and encoder as the ABI. -/
scoped instance {τ : Ty} [Value α τ] (x : α) : CoeDep α x (Expr V τ) :=
  ⟨.const (toVal x)⟩

scoped instance (b : Bool) : CoeDep Bool b (Expr V .bool) := ⟨.const b⟩

/-- Use a typed statement as an action, preserving its result type. -/
scoped instance {ι : Operand} : Coe (Stmt V ι τ) (Code V ι (Expr V τ)) := ⟨Code.stmt⟩
scoped instance {ι : Operand} : Coe (Stmt V ι .unit) (Code V ι Unit) := ⟨Code.exec⟩

/-- Marks the message about a read of the installed value in code written
for every contract, so that one declaration reports it once. -/
def readEverywhere : Lean.Name := `Omegyu.Dsl.readEverywhere

open Lean Elab Term in
/-- Whether `stx` is the name `immutable`, as this library defines it. -/
def isInstalledRead (stx : Syntax) : TermElabM Bool := do
  unless stx.isIdent && stx.getId == `immutable do return false
  if ((← getLCtx).findFromUserName? `immutable).isSome then return false
  return (← resolveGlobalName `immutable).any (·.1 == ``Omegyu.immutable)

open Lean Meta in
/-- The Lean type that names a type of the language, where a `Value`
instance without parameters says: `U256` for `Ty.u256`. -/
def namedValue? (τ : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let query := mkApp2 (mkConst ``Omegyu.Value) (← mkFreshExprMVar (mkSort Level.one)) τ
  for found in ← (← getGlobalInstancesIndex).getUnify query do
    -- An instance with parameters names no one type.
    let type ← inferType found.val
    let_expr Omegyu.Value named ty := type | continue
    if ← withNewMCtxDepth (isDefEq ty τ) then return some named
  return none

open Lean Meta in
/-- A type of values as its author names it: a record by its name, a type
written as a Lean type by that type, and any other as Lean prints it. -/
def shownValue (value : Lean.Expr) : MetaM MessageData := do
  if let .const (.str record "Expr") _ := value.getAppFn then
    if (← getEnv).contains record then return .ofConstName record
  if value.isAppOfArity ``Omegyu.Expr 2 then
    let τ := value.appArg!
    if τ.isAppOf ``Omegyu.Ty.of then return ← Derived.inline τ.getAppArgs[0]!
    if let some named ← namedValue? τ then return ← Derived.inline named
  Derived.inline value

open Lean Elab Term Meta in
/-- Whether `stx` is `immutable` where a value of another type than the
installed one is expected. The installed value has one type, which its
contract's constructor returns, and no annotation reads it as another. The
mistake is reported here, in those terms. `vars`, `installed` and `value`
are the arguments of the code's type. -/
def readsOtherwise (stx : Syntax) (vars installed value : Lean.Expr) : TermElabM Bool := do
  unless ← isInstalledRead stx do return false
  let installed ← instantiateMVars installed
  let value ← instantiateMVars value
  -- A type that is still open takes the name of the installed value.
  if installed.hasExprMVar || value.getAppFn.isMVar then return false
  let named ← mkFreshExprMVar (mkSort Level.one)
  let name := mkApp3 (mkConst ``Omegyu.Operand.NamedAt) installed vars named
  let some _ ← synthInstance? name | return false
  if ← withoutModifyingState (isDefEq value named) then return false
  -- Name the variables that an annotation left out.
  for unknown in ← getMVars value do
    if ← isDefEq (← unknown.getType) (← inferType vars) then
      discard <| isDefEq (.mvar unknown) vars
  logErrorAt stx m!"`immutable` is the `{← Derived.inline installed}` that this contract's \
    constructor returns, but this code reads it as `{← shownValue (← instantiateMVars value)}`. \
    The installed value has no other type: read it as it is, with `let terms ← immutable`."
  discard <| addTermInfo stx (← mkConstWithFreshMVarLevels ``Omegyu.immutable)
  return true

open Lean Elab Term Meta in
/-- Whether `stx` is `immutable` in code written for every contract.
`installed` is the operand of the surrounding code. In `Action`,
`Constructor` and `IFoo.Impl` it is a variable that the author never named,
so the code has no installed value to read. The mistake is reported here,
once per declaration. Code that names its operand reads a value it knows
nothing about, as before. -/
def readsEverywhere (stx : Syntax) (installed : Lean.Expr) : TermElabM Bool := do
  unless ← isInstalledRead stx do return false
  let .fvar binder ← instantiateMVars installed | return false
  unless (← binder.getDecl).userName.hasMacroScopes do return false
  unless (← Core.getMessageLog).toList.any (·.data.hasTag (· == readEverywhere)) do
    logErrorAt stx (.tagged readEverywhere m!"`immutable` reads the value that this contract's \
      constructor installed, but this code is written for every contract, so there is no \
      such value to read. Give the code the type of one contract's: `IFoo.Impl.Given T` for \
      handlers or `Action.Given T [A] R` for a helper, where the constructor returns `T`. A \
      constructor runs before any value is installed and can't read one.")
  discard <| addTermInfo stx (← mkConstWithFreshMVarLevels ``Omegyu.immutable)
  return true

open Lean Elab Term Meta in
/-- `immutable` where an action is expected, in code written for every
contract or where a value of another type is expected: report it in the
author's terms. Every other identifier, and `immutable` anywhere else, is
left to Lean. -/
@[scoped term_elab ident]
def elabInstalled : TermElab := fun stx expected? => do
  unless stx.getId == `immutable do throwUnsupportedSyntax
  let some expected := expected? | throwUnsupportedSyntax
  let expected ← whnfR (← instantiateMVars expected)
  let_expr Code vars installed value := expected | throwUnsupportedSyntax
  if ← readsEverywhere stx installed then
    -- Nothing is known about what the code gives: keep its uses quiet.
    if value.isMVar then value.mvarId!.assign (← mkSorry (mkSort Level.one) true)
    return ← mkSorry (← instantiateMVars expected) true
  unless ← readsOtherwise stx vars installed value do throwUnsupportedSyntax
  mkSorry (← instantiateMVars expected) true

open Lean Elab Do Meta Parser.Term in
/-- Bind actions, statements and strict expressions in a contract. Let
Lean handle other monads and code needing an expected action type. -/
@[scoped doElem_elab Lean.Parser.Term.doExpr]
def elabValue : DoElab := fun stx dec => do
  let `(doExpr| $e:term) := stx | throwUnsupportedSyntax
  unless (← read).monadInfo.m.isAppOfArity ``Omegyu.Code 2 do throwUnsupportedSyntax
  -- The monad is `Code V ι`: the variables come before the installed operand.
  let vars := (← read).monadInfo.m.appFn!.appArg!
  let installed := (← read).monadInfo.m.appArg!
  if ← readsEverywhere e installed then
    -- Nothing is known about what the code binds: keep its uses quiet.
    discard <| isDefEq dec.resultType (← mkSorry (mkSort Level.one) true)
    return ← dec.mkBindUnlessPure (← mkSorry (← mkMonadApp dec.resultType) true)
  -- `let x : T ← immutable` reads the installed value at its own type alone.
  if ← readsOtherwise e vars installed dec.resultType then
    return ← dec.mkBindUnlessPure (← mkSorry (← mkMonadApp dec.resultType) true)
  let result ← whnf (← instantiateMVars dec.resultType)
  unless result.isMVar || result.isAppOfArity ``Omegyu.Expr 2 do throwUnsupportedSyntax
  let saved ← saveState
  let bindCode := fun action => do
    let action ← Term.ensureHasType (← mkMonadApp dec.resultType) action
    -- The surrounding code fixes the installed operand of an action elaborated
    -- on its own. An instance that waits for it names the result, as for
    -- `immutable`, and what follows needs that name.
    Term.synthesizeSyntheticMVars (postpone := .yes)
    dec.mkBindUnlessPure action
  let bindValue := fun term => do
    -- Fix the alias before `val` exposes its wire index.
    if result.isMVar then discard <| isDefEq dec.resultType (← inferType term)
    -- A value names no operand, so take the one of the surrounding code.
    bindCode (← mkAppOptM ``Omegyu.val #[vars, installed, none, term])
  -- Resolve constraints like a fold accumulator width before elaborating
  -- a comparison in the next line. Leave contextual terms open.
  if let some probe ← Term.commitIfNoErrors? (Term.withSynthesize
      (Term.elabTerm e none) (postpone := .partial)) then
    -- Reuse the inferred term. Never evaluate a nested action a second time.
    let inferred ← instantiateMVars (← inferType probe)
    if (← whnfR inferred).isAppOfArity ``Omegyu.Code 3 then return ← bindCode probe
    let type ← whnf inferred
    if type.isAppOfArity ``Omegyu.Expr 2 then return ← bindValue probe
    -- With no expected result the two statement coercions can both apply.
    if type.isAppOfArity ``Omegyu.Stmt 3 then
      return ← bindCode (← mkAppM ``Omegyu.Code.stmt #[probe])
    -- A typed host value supplies its own ABI index and source name.
    if result.isMVar && !inferred.hasExprMVar then
      if let some term ← Term.commitIfNoErrors? (mkAppM ``Omegyu.Expr.literal #[vars, probe]) then
        return ← bindValue term
  -- Contextual literals, projections and operators can need the invocation
  -- parameter or the expected type of the final expression.
  saved.restore
  let expected ← if !result.isMVar then pure dec.resultType else do
    let τ ← mkFreshExprMVar (mkConst ``Ty)
    pure (mkApp2 (mkConst ``Omegyu.Expr) vars τ)
  let some term ← Term.commitIfNoErrors? (Term.withSynthesize
      (Term.elabTermEnsuringType e expected)) | throwUnsupportedSyntax
  bindValue term

/-- A tuple of values, without names for its members: `tuple% x, y`. -/
scoped syntax "tuple% " term,* : term

macro_rules
  | `(tuple% ) => `(Expr.const (τ := Ty.unit) ())
  | `(tuple% $x) => `(Expr.cons (ns := []) $x (tuple% ))
  | `(tuple% $x, $xs,*) => `(Expr.cons (ns := []) $x (tuple% $xs,*))

open Lean Elab Term Meta in
/-- Lean expands tuple notation to nested `Prod.mk` applications before
term elaboration. Only an expected EVM expression changes that reading.
In particular host pairs and pattern matching retain their usual meaning. -/
@[scoped term_elab Lean.Parser.Term.app]
def elabPair : TermElab := fun stx expected? => do
  unless stx[0].isIdent && stx[0].getId.eraseMacroScopes == ``Prod.mk do
    throwUnsupportedSyntax
  let some expected := expected? | throwUnsupportedSyntax
  let ty ← whnf (← instantiateMVars expected)
  unless ty.isAppOfArity ``Omegyu.Expr 2 do throwUnsupportedSyntax
  let `(Prod.mk $a $b) := stx | throwUnsupportedSyntax
  elabTerm (← `(tuple% $a, $b)) expected?

/-! ## One error for a failed default

Lean elaborates the terms below as it always does. The defaults that they
leave pending then report a failure where the term reports its errors:
see `Derived.reporting`. Without that, the default of a contract composed
as `(a.module ++ b.module).deployed …`, or of a configuration written
`{}`, fails behind Lean's notice about a parameter that the author never
wrote.

The elaborators have no docstring, because a hover over a term shows the
docstring of the term's elaborator. -/

open Lean Elab Term in
@[scoped term_elab Lean.Parser.Term.app]
def elabReportingApp : TermElab := fun stx expected? => do
  -- A pair is `elabPair`'s, whichever of the two Lean asks first.
  if stx[0].isIdent && stx[0].getId.eraseMacroScopes == ``Prod.mk then throwUnsupportedSyntax
  Derived.reporting stx (elabApp stx expected?)

open Lean Elab Term in
@[scoped term_elab Lean.Parser.Term.proj]
def elabReportingProj : TermElab := fun stx expected? =>
  Derived.reporting stx (elabProj stx expected?)

open Lean Elab Term in
@[scoped term_elab Lean.Parser.Term.pipeProj]
def elabReportingPipe : TermElab := fun stx expected? =>
  Derived.reporting stx (elabPipeProj stx expected?)

open Lean Elab Term in
@[scoped term_elab choice]
def elabReportingChoice : TermElab := fun stx expected? =>
  Derived.reporting stx (elabChoice stx expected?)

/-- Run the failure action and compute its arguments only if `c` is false. -/
scoped syntax "require " term " else " term : doElem
scoped syntax term:max " ≔ " term : doElem
scoped syntax term:max " += " term : doElem
scoped syntax term:max " -= " term : doElem

open Lean in
/-- Bind the location before the load. An action in a key runs once, even
when the right operand changes the state used to compute that key. -/
private def updateCell (place op value : Term) : MacroM Syntax :=
  `(doElem| do
    let cell := $place
    cell.set ($op (← cell.load) $value))

macro_rules
  | `(doElem| require $c else $e) => `(doElem| requireElse $c (do $e:term))
  | `(doElem| $place:term ≔ $value) => `(doElem| ($place).set $value)
  | `(doElem| $place:term += $value) => do updateCell place (← `(HAdd.hAdd)) value
  | `(doElem| $place:term -= $value) => do updateCell place (← `(HSub.hSub)) value

open Lean Elab Term in
/-- Lean lifts nested actions before expanding term macros. Put an effectful
right operand in its own `do` block while the original operand boundaries
are still visible. Return whether the parent can lift an action from here.
Nested `do` terms have their own monad and handle their own actions. -/
private def shortCircuit (stx : Syntax) : TermElabM (Syntax × Bool) := do
  let .node info kind args := stx | return (stx, false)
  if stx.isQuot || kind == ``Parser.Term.do then return (stx, false)
  let mut nested := kind == ``Parser.Term.nestedAction
  let mut last := false
  let mut children := Array.emptyWithCapacity args.size
  for arg in args.attach do
    let (child, lifts) ← shortCircuit arg.val
    nested := nested || lifts
    last := lifts
    children := children.push child
  let out := Syntax.node info kind children
  if last then
    match out with
    | `($x && $y) =>
      return ((← withRef stx `((← branch (α := Expr _ .bool) $x (do return $y) (pure false)))).raw, true)
    | `($x || $y) =>
      return ((← withRef stx `((← branch (α := Expr _ .bool) $x (pure true) (do return $y)))).raw, true)
    | _ => pure ()
  return (out, nested)
termination_by sizeOf stx
decreasing_by exact Nat.lt_of_lt_of_le (Array.sizeOf_lt_of_mem arg.property) (by simp)

open Lean Elab Term Meta in
/-- Keep ordinary Lean blocks and pure Boolean expressions on their normal
elaboration path. A nested block can infer its monad from an action. -/
@[scoped term_elab Lean.Parser.Term.do]
def elabConditionalActions : TermElab := fun stx expected? => do
  let `(do $seq:doSeq) := stx | throwUnsupportedSyntax
  let candidate := seq.raw.find? fun term =>
    match term with
    | `($_ && $y) | `($_ || $y) => (y.raw.find? (·.isOfKind ``Parser.Term.nestedAction)).isSome
    | _ => false
  if candidate.isNone then throwUnsupportedSyntax
  tryPostponeIfNoneOrMVar expected?
  let ty ← expected?.mapM fun ty => do whnfR (← instantiateMVars ty)
  if let some ty := ty then
    unless ty.getAppFn.isMVar || ty.isAppOfArity ``Omegyu.Code 3 do throwUnsupportedSyntax
  if ty.isNone || ty.any (·.getAppFn.isMVar) then
    let saved ← saveState
    let result ← Do.elabDo stx expected?
    unless (← whnfR (← instantiateMVars (← inferType result))).isAppOfArity ``Omegyu.Code 3 do
      return result
    saved.restore
  let (body, _) ← shortCircuit seq.raw
  let block ← `(do $(⟨body⟩):doSeq)
  withMacroExpansion stx block <| Do.elabDo block expected?

end Dsl
end Omegyu
