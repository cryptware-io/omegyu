import Omegyu.Evm.Asm
import Omegyu.Compile.Assembly.Cost

/-!
# Symbolic words

What the checker of the optimiser (`Omegyu/Compile/Assembly/Check.lean`)
knows of a value of the stack: a value of the stack where a stretch of code
starts, a label pushed, a literal, the end of the code plus some bytes, what
an effect left, or a pure operation on such values.

Values are built in a normal form, so that a word computed in two ways the
optimiser's rules relate is the same value: an operation on literals is
folded by the machine's own `Op.plan`, the operands of a commutative
operation are ordered, `GT` and `SGT` become `LT` and `SLT` of exchanged
operands, an operand that the operation ignores goes, and a boolean
negated twice is itself.  A branch tests a word only against zero, which
`truth` normalises further.
-/

namespace Omegyu.Compile.Assembly.Check

open Omegyu.Evm (Op Label)

/-- A value of the stack, as the checker knows it. -/
inductive Sym where
  /-- The value `i` deep in the stack where the code started. -/
  | slot (i : Nat)
  /-- A label pushed. -/
  | label (l : Label)
  /-- A literal. -/
  | word (w : U256)
  /-- The end of the code plus `extra` bytes. -/
  | codeEnd (extra : Nat)
  /-- The word the `k`-th effect since the start left. -/
  | result (k : Nat)
  /-- Pure operations, the top operand first. -/
  | un (o : Op) (a : Sym)
  | bin (o : Op) (a b : Sym)
  | tern (o : Op) (a b c : Sym)
  deriving DecidableEq, Repr, Inhabited

namespace Sym

/-- The order of the constructors. -/
def rank : Sym → Nat
  | slot _ => 0
  | label _ => 1
  | word _ => 2
  | codeEnd _ => 3
  | result _ => 4
  | un .. => 5
  | bin .. => 6
  | tern .. => 7

/-- A total order on values, which orders the operands of a commutative
operation; any order would be sound. -/
def cmp : Sym → Sym → Ordering
  | slot i, slot j => compare i j
  | label a, label b => compare a b
  | word v, word w => compare v.toNat w.toNat
  | codeEnd a, codeEnd b => compare a b
  | result a, result b => compare a b
  | un o a, un p b => (compare o.opcode p.opcode).then (cmp a b)
  | bin o a b, bin p c d => (compare o.opcode p.opcode).then ((cmp a c).then (cmp b d))
  | tern o a b c, tern p d e f =>
    (compare o.opcode p.opcode).then ((cmp a d).then ((cmp b e).then (cmp c f)))
  | x, y => compare x.rank y.rank

end Sym

/-- A scene that pure operations do not read. -/
def quiet : Evm.Scene := { world := {} }

/-- A message that pure operations do not read. -/
def nobody : Evm.Message := { self := 0, code := .empty, caller := 0, origin := 0 }

/-- The word a pure operation leaves on words, as the machine computes it. -/
def fold (o : Op) (ws : List U256) : Option U256 :=
  if isPure o then
    match o.plan nobody {} quiet ws with
    | .reach [] effect =>
      match effect () with
      | .next [v] _ => some v
      | _ => none
    | _ => none
  else none

/-- The operations whose two operands commute. -/
def commutes (o : Op) : Bool := [Op.add, .mul, .and, .or, .xor, .eq].contains o

/-- Whether a value is 0 or 1. -/
def boolean : Sym → Bool
  | .un .iszero _ => true
  | .bin o _ _ => [Op.lt, .slt, .eq].contains o
  | _ => false

namespace Sym

/-- Whether a value is a word where it is defined: neither a value of the
start nor a label, either of which may be a label. -/
def isWord : Sym → Bool
  | slot _ | label _ => false
  | _ => true

/-- A unary operation, normalised. -/
def un' (o : Op) (a : Sym) : Sym :=
  match a with
  | word w =>
    match fold o [w] with
    | some v => word v
    | none => un o a
  | un .iszero b => if o == .iszero && boolean b then b else un o a
  | _ => un o a

/-- `GT` and `SGT` as `LT` and `SLT` of the operands exchanged. -/
def mirror (o : Op) (a b : Sym) : Op × Sym × Sym :=
  match o with
  | .gt => (.lt, b, a)
  | .sgt => (.slt, b, a)
  | o => (o, a, b)

/-- The operands of a commutative operation in order. -/
def order (o : Op) (a b : Sym) : Sym × Sym :=
  if commutes o && cmp b a == .lt then (b, a) else (a, b)

/-- The operand that a literal operand `v` leaves alone, if one is `v`. -/
def other (v : U256) (a b : Sym) : Option Sym :=
  if a == word v then some b else if b == word v then some a else none

/-- A binary operation without an operand it ignores. -/
def simplify (o : Op) (a b : Sym) : Sym :=
  match o with
  | .add | .or | .xor => (other 0 a b).getD (bin o a b)
  | .mul => if a == word 0 || b == word 0 then word 0 else (other 1 a b).getD (bin o a b)
  | .shl | .shr => if a == word 0 then b else bin o a b
  | .eq =>
    match other 0 a b with
    | some x => un' .iszero x
    | none => bin o a b
  | _ => bin o a b

/-- A binary operation, normalised; the first operand is the top. -/
def bin' (o : Op) (a b : Sym) : Sym :=
  match a, b with
  | word x, word y =>
    match fold o [x, y] with
    | some v => word v
    | none => bin o a b
  | _, _ =>
    let (o, a, b) := mirror o a b
    let (a, b) := order o a b
    simplify o a b

/-- A ternary operation, normalised. -/
def tern' (o : Op) (a b c : Sym) : Sym :=
  match a, b, c with
  | word x, word y, word z =>
    match fold o [x, y, z] with
    | some v => word v
    | none => tern o a b c
  | _, _, _ => tern o a b c

/-- A pure operation on its operands, the top first, normalised; `none` for
another number of operands. -/
def apply (o : Op) : List Sym → Option Sym
  | [a] => some (un' o a)
  | [a, b] => some (bin' o a b)
  | [a, b, c] => some (tern' o a b c)
  | _ => none

end Sym

/-- What a branch tests of a value: `(negated, core)`, the value being
nonzero exactly when `core` is, or, if `negated`, exactly when `core` is
zero. All literals share one core so that reversing a branch on a
literal and folding its ISZERO preserves the two successor pairs. -/
def truth : Sym → Bool × Sym
  | .un .iszero a => let (n, c) := truth a; (!n, c)
  | .bin .eq a b => (true, .bin' .xor a b)
  | .bin .sub a b => (false, .bin' .xor a b)
  | .word w => (w == 0, .word 1)
  | s => (false, s)

end Omegyu.Compile.Assembly.Check
