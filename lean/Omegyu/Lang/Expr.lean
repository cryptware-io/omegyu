import Omegyu.Lang.State
import Omegyu.Lang.Abi

/-!
# Expressions

Expressions read the context of the call and compute; they never read or
write the contract's state, so an expression means the same wherever it
stands in a method.  Arithmetic is checked: a result out of range or a zero
divisor fails with Solidity's `Panic`, and the wrapping operations are
separate and explicit.  `and`, `or` and `ite` evaluate only the operands they
need, as Solidity's `&&`, `||` and `?:` do.  An integer wider than a word has
its operations in `WideOp`, a signed integer in `SignedOp`, where checked
arithmetic is exact on `Int`.  An operation of one operand may fail too: a
checked conversion between integer types (`UnOp.fit`) and the negation of a
signed integer.

Variables are a parameter `V`, a type of variables for each type of the
language: values when an expression is evaluated, stack positions when it is
compiled.  An expression written for every `V` cannot inspect its
variables, so both readings see the same program.
-/

namespace Omegyu

/-- A fact of the call a contract runs in. -/
inductive EnvVar : Ty → Type where
  | self : EnvVar .address
  | caller : EnvVar .address
  | origin : EnvVar .address
  | callvalue : EnvVar .u256
  | timestamp : EnvVar .u256
  | blockNumber : EnvVar .u256
  | chainId : EnvVar .u256
  | coinbase : EnvVar .address
  | prevRandao : EnvVar .u256
  | gasLimit : EnvVar .u256
  | baseFee : EnvVar .u256
  | blobBaseFee : EnvVar .u256
  | gasPrice : EnvVar .u256
  deriving DecidableEq, Repr

/-- Which hash to read at an index supplied by the contract. -/
inductive EnvHash where
  | block | blob
  deriving DecidableEq, Repr

def EnvHash.eval (env : Env) (index : U256) : EnvHash → U256
  | block => env.toBlock.hashAt index
  | blob => env.tx.blobHash index

/-- Which integer type a type is: its values are integers, of a width that
bounds them. -/
inductive Integer : Ty → Type where
  | uint (n : Fin 257) : Integer (.uint n)
  | int (n : Fin 257) : Integer (.int n)
  | wide (k : Nat) : Integer (.wide k)
  deriving DecidableEq, Repr

namespace Integer

/-- The integer a value is. -/
def toInt : Integer τ → τ.denote → Int
  | uint _, x => x.toNat
  | int _, x => x.toInt
  | wide _, x => x.toNat

/-- Whether the type holds an integer: from 0 below `2 ^ n` unsigned, from
`-2 ^ (n - 1)` below `2 ^ (n - 1)` signed, and only 0 at no bits. -/
def holds : Integer τ → Int → Bool
  | uint n, i => decide (0 ≤ i ∧ i < 2 ^ n.val)
  | int n, i => decide (-2 ^ n.val ≤ 2 * i ∧ 2 * i < 2 ^ n.val)
  | wide k, i => decide (0 ≤ i ∧ i < 2 ^ (256 * (k + 2)))

/-- The value an integer is modulo the type's width, as the type reads it. -/
def ofInt : Integer τ → Int → τ.denote
  | uint n, i => BitVec.ofInt n.val i
  | int n, i => BitVec.ofInt n.val i
  | wide _, i => BitVec.ofInt _ i

/-- An integer as a value of the type, failing with an overflow when the
type does not hold it. -/
def exact (t : Integer τ) (i : Int) : Except Failure τ.denote :=
  if t.holds i then pure (t.ofInt i) else throw (.panic 0x11)

end Integer

/-- Width in bits of a fixed byte string. -/
abbrev Ty.fixedBits (n : Fin 33) : Fin 257 := ⟨8 * n.val, by omega⟩

/-- An operation of one operand. -/
inductive UnOp : Ty → Ty → Type where
  | not : UnOp .bool .bool
  /-- The complement of every bit of an integer. -/
  | complement {a} (t : Integer a) : UnOp a a
  /-- An integer in an integer type, modulo its width: the low bits, or the
  integer sign-extended, or extended with zeros.  Solidity's explicit
  conversions are these. -/
  | cast {a b} (s : Integer a) (t : Integer b) : UnOp a b
  /-- An integer in an integer type, failing with an overflow when the type
  does not hold it. -/
  | fit {a b} (s : Integer a) (t : Integer b) : UnOp a b
  /-- The negation of a signed integer, failing with an overflow for the
  least, which has none. -/
  | neg {n} : UnOp (.int n) (.int n)
  | addressToUint : UnOp .address .u160
  | uintToAddress : UnOp .u160 .address
  | boolToUint {n} : UnOp .bool (.uint n)
  /-- The number of bytes of a byte string. -/
  | length : UnOp .bytes .u256
  /-- Reinterpret at the same width. The ABI aligns fixed bytes
  to the left and unsigned integers to the right. -/
  | uintToFixed {m} (n : Fin 33) (width : m = Ty.fixedBits n) : UnOp (.uint m) (.fixed n)
  | fixedToUint {m} (n : Fin 33) (width : m = Ty.fixedBits n) : UnOp (.fixed n) (.uint m)
  | abiEncode {ts : List Ty} : UnOp (.tuple ts) .bytes
  | packBE {n : Fin 257} (whole : n.val % 8 = 0) : UnOp (.uint n) .bytes
  /-- The Keccak-256 hash of a byte string. -/
  | keccak : UnOp .bytes .bytes32
  /-- A string's bytes, and bytes as a string: the same bytes. -/
  | stringToBytes : UnOp .string .bytes
  | bytesToString : UnOp .bytes .string
  /-- The number of values of an array. -/
  | count {a} : UnOp (.array a) .u256
  /-- The values of a fixed array as an array, and an array of `n` values
  as a fixed array, failing with Solidity's panic for an index out of range
  when it has another number. -/
  | toArray {a n p} : UnOp (.vector a n p) (.array a)
  | ofArray {a n p} : UnOp (.array a) (.vector a n p)
  /-- A tuple of `n` values of one type as a fixed array of them. -/
  | ofTuple {τs a n p} : τs = List.replicate n a → UnOp (.tuple τs) (.vector a n p)
  /-- A value of an alternative as a value of the sum. -/
  | inj {τs ns l τ} (m : Member τs τ) : UnOp τ (.sum τs ns l)
  /-- Whether a sum holds an alternative. -/
  | is {τs ns l τ} (m : Member τs τ) : UnOp (.sum τs ns l) .bool
  /-- The value of an alternative that a sum holds, and the alternative's
  zero when it holds another: what the sum's words hold there. -/
  | payload {τs ns l τ} (m : Member τs τ) : UnOp (.sum τs ns l) τ
  deriving DecidableEq, Repr

/-- An operation on an integer of `256 * (k + 2)` bits and a second operand,
as the arithmetic of one-word integers has it. -/
inductive WideOp (k : Nat) : Ty → Ty → Type where
  /-- Sum, difference and product, failing when out of range. -/
  | add : WideOp k (.wide k) (.wide k)
  | sub : WideOp k (.wide k) (.wide k)
  | mul : WideOp k (.wide k) (.wide k)
  /-- Quotient and remainder, failing for a zero divisor. -/
  | div : WideOp k (.wide k) (.wide k)
  | mod : WideOp k (.wide k) (.wide k)
  /-- Sum, difference and product modulo `2 ^ (256 * (k + 2))`. -/
  | wrapAdd : WideOp k (.wide k) (.wide k)
  | wrapSub : WideOp k (.wide k) (.wide k)
  | wrapMul : WideOp k (.wide k) (.wide k)
  | bitAnd : WideOp k (.wide k) (.wide k)
  | bitOr : WideOp k (.wide k) (.wide k)
  | bitXor : WideOp k (.wide k) (.wide k)
  /-- Shifts by a word; zero from the width on. -/
  | shl : WideOp k .u256 (.wide k)
  | shr : WideOp k .u256 (.wide k)
  | lt : WideOp k (.wide k) .bool
  | le : WideOp k (.wide k) .bool
  /-- The quotient by a word, failing for a zero divisor and, with an
  overflow, when it does not fit a word. -/
  | quotient : WideOp k .u256 .u256
  deriving DecidableEq, Repr

/-- An operation on a signed integer of `n` bits and a second operand, as
Solidity's arithmetic of signed integers has it. -/
inductive SignedOp (n : Fin 257) : Ty → Ty → Type where
  /-- Sum, difference and product, failing when out of range. -/
  | add : SignedOp n (.int n) (.int n)
  | sub : SignedOp n (.int n) (.int n)
  | mul : SignedOp n (.int n) (.int n)
  /-- The quotient rounded toward zero, failing for a zero divisor and for
  the least value divided by -1. -/
  | div : SignedOp n (.int n) (.int n)
  /-- The remainder, of the dividend's sign, failing for a zero divisor. -/
  | mod : SignedOp n (.int n) (.int n)
  /-- Sum, difference and product modulo `2 ^ n`. -/
  | wrapAdd : SignedOp n (.int n) (.int n)
  | wrapSub : SignedOp n (.int n) (.int n)
  | wrapMul : SignedOp n (.int n) (.int n)
  | bitAnd : SignedOp n (.int n) (.int n)
  | bitOr : SignedOp n (.int n) (.int n)
  | bitXor : SignedOp n (.int n) (.int n)
  /-- Shifts by a word: to the left losing the bits shifted out, to the
  right copying the sign. -/
  | shl : SignedOp n .u256 (.int n)
  | shr : SignedOp n .u256 (.int n)
  | lt : SignedOp n (.int n) .bool
  | le : SignedOp n (.int n) .bool
  deriving DecidableEq, Repr

/-- An operation of two operands. -/
inductive BinOp : Ty → Ty → Ty → Type where
  /-- Sum, difference and product, failing when out of range. -/
  | add {n} : BinOp (.uint n) (.uint n) (.uint n)
  | sub {n} : BinOp (.uint n) (.uint n) (.uint n)
  | mul {n} : BinOp (.uint n) (.uint n) (.uint n)
  /-- Quotient and remainder, failing for a zero divisor. -/
  | div {n} : BinOp (.uint n) (.uint n) (.uint n)
  | mod {n} : BinOp (.uint n) (.uint n) (.uint n)
  /-- Sum, difference and product modulo `2 ^ n`. -/
  | wrapAdd {n} : BinOp (.uint n) (.uint n) (.uint n)
  | wrapSub {n} : BinOp (.uint n) (.uint n) (.uint n)
  | wrapMul {n} : BinOp (.uint n) (.uint n) (.uint n)
  | bitAnd {n} : BinOp (.uint n) (.uint n) (.uint n)
  | bitOr {n} : BinOp (.uint n) (.uint n) (.uint n)
  | bitXor {n} : BinOp (.uint n) (.uint n) (.uint n)
  /-- Shifts of the first operand by the second; zero from `n` bits on. -/
  | shl {n} : BinOp (.uint n) (.uint n) (.uint n)
  | shr {n} : BinOp (.uint n) (.uint n) (.uint n)
  | lt {n} : BinOp (.uint n) (.uint n) .bool
  | le {n} : BinOp (.uint n) (.uint n) .bool
  | eq {τ} : BinOp τ τ .bool
  /-- Read a big-endian word, with trailing zeros for a partial word. -/
  | chunk : BinOp .bytes .u256 .u256
  /-- The bytes of the first operand followed by those of the second. -/
  | concat : BinOp .bytes .bytes .bytes
  /-- The value of an array at an index, failing beyond its last. -/
  | item {a} : BinOp (.array a) .u256 a
  /-- An array with one more value after its last. -/
  | snoc {a} : BinOp (.array a) a (.array a)
  /-- The value of a fixed array at an index, failing from its count on. -/
  | index {a n p} : BinOp (.vector a n p) .u256 a
  /-- An operation on a wide integer. -/
  | wide {k b c} : WideOp k b c → BinOp (.wide k) b c
  /-- An operation on a signed integer. -/
  | signed {n b c} : SignedOp n b c → BinOp (.int n) b c
  deriving DecidableEq, Repr

/-- An expression over variables `V`. -/
inductive Expr (V : Ty → Type) : Ty → Type where
  | var {τ} : V τ → Expr V τ
  | const {τ} : τ.denote → Expr V τ
  | env {τ} : EnvVar τ → Expr V τ
  | envHash : EnvHash → Expr V .u256 → Expr V .bytes32
  | un {a b} : UnOp a b → Expr V a → Expr V b
  | bin {a b c} : BinOp a b c → Expr V a → Expr V b → Expr V c
  /-- A tuple of a first member and the members of another; built from
  `.const ()`, the tuple of none.  The names it has are the context's. -/
  | cons {a as ns} : Expr V a → Expr V (.tuple as) → Expr V (.tuple (a :: as) ns)
  /-- A member of a tuple. -/
  | get {τs ns τ} : Member τs τ → Expr V (.tuple τs ns) → Expr V τ
  /-- A tuple with one member replaced. -/
  | set {τs ns τ} : Member τs τ → Expr V (.tuple τs ns) → Expr V τ → Expr V (.tuple τs ns)
  /-- A fixed array with the value at an index replaced, failing from its
  count on. -/
  | update {a n p} : Expr V (.vector a n p) → Expr V .u256 → Expr V a → Expr V (.vector a n p)
  /-- The second operand is evaluated only when the first is true. -/
  | and : Expr V .bool → Expr V .bool → Expr V .bool
  /-- The second operand is evaluated only when the first is false. -/
  | or : Expr V .bool → Expr V .bool → Expr V .bool
  /-- Only the chosen branch is evaluated. -/
  | ite {τ} : Expr V .bool → Expr V τ → Expr V τ → Expr V τ

namespace EnvVar

def eval : EnvVar τ → Context → τ.denote
  | self, c => c.self
  | caller, c => c.caller
  | origin, c => c.origin
  | callvalue, c => c.callvalue
  | timestamp, c => c.timestamp
  | blockNumber, c => c.number
  | chainId, c => c.chainId
  | coinbase, c => c.coinbase
  | prevRandao, c => c.prevrandao
  | gasLimit, c => c.gasLimit
  | baseFee, c => c.basefee
  | blobBaseFee, c => c.blobbasefee
  | gasPrice, c => c.tx.gasPrice

end EnvVar

/-- The values of a tuple of `n` values of one type, in order. -/
def Values.ofReplicate {a : Ty} : (n : Nat) → Values (List.replicate n a) → List a.denote
  | 0, () => []
  | n + 1, (x, xs) => x :: ofReplicate n xs

@[simp] theorem Values.length_ofReplicate {a : Ty} :
    (n : Nat) → (xs : Values (List.replicate n a)) → (ofReplicate n xs).length = n
  | 0, () => rfl
  | n + 1, (_, xs) => by simp [ofReplicate, length_ofReplicate n xs]

namespace UnOp

/-- Whether an operation never fails. -/
def total : UnOp a b → Bool
  | fit _ _ | neg | ofArray => false
  | _ => true

/-- What an operation computes, or its failure. -/
def eval : UnOp a b → a.denote → Except Failure b.denote
  | not, x => pure !x
  | complement (.uint _), x | complement (.int _), x | complement (.wide _), x => pure (~~~x)
  | cast s t, x => pure (t.ofInt (s.toInt x))
  | fit s t, x => t.exact (s.toInt x)
  | neg (n := n), x => (Integer.int n).exact (-x.toInt)
  | addressToUint, x => pure x
  | uintToAddress, x => pure x
  | boolToUint, x => pure (if x then 1#_ else 0#_)
  | length, x => pure (BitVec.ofNat 256 x.length)
  | uintToFixed n width, x => pure (width ▸ x : (Ty.uint (Ty.fixedBits n)).denote)
  | fixedToUint n width, x => pure (width.symm ▸ (x : (Ty.uint (Ty.fixedBits n)).denote))
  | abiEncode (ts := ts), x => pure (Bytes.unpack (Values.encode ts x))
  | packBE whole, x => pure (Bytes.bigEndian x whole)
  | keccak, x => pure (U256.ofBytes (Keccak.hash ⟨x.toArray⟩))
  | stringToBytes, x => pure x
  | bytesToString, x => pure x
  | count, xs => pure (BitVec.ofNat 256 xs.length)
  | toArray, xs => pure xs.1
  | ofArray (n := n), xs => if h : xs.length = n then pure ⟨xs, h⟩ else throw (.panic 0x32)
  | ofTuple (n := n) h, xs =>
    pure ⟨Values.ofReplicate n (h ▸ xs), Values.length_ofReplicate n (h ▸ xs)⟩
  | inj m, x => pure (m.inj x)
  | is (τs := τs) m, v => pure (decide (Choice.index τs v = m.index))
  | payload (τs := τs) m, v => pure (Values.get m (Choice.spread τs v))

end UnOp

namespace WideOp

/-- Whether an operation never fails. -/
def total : WideOp k b c → Bool
  | add | sub | mul | div | mod | quotient => false
  | _ => true

/-- What an operation computes, or its failure. -/
def eval : WideOp k b c → (Ty.wide k).denote → b.denote → Except Failure c.denote
  | add, x, y =>
    if x.toNat + y.toNat < 2 ^ (256 * (k + 2)) then pure (x + y) else throw (.panic 0x11)
  | sub, x, y => if y.toNat ≤ x.toNat then pure (x - y) else throw (.panic 0x11)
  | mul, x, y =>
    if x.toNat * y.toNat < 2 ^ (256 * (k + 2)) then pure (x * y) else throw (.panic 0x11)
  | div, x, y => if y = 0 then throw (.panic 0x12) else pure (x / y)
  | mod, x, y => if y = 0 then throw (.panic 0x12) else pure (x % y)
  | wrapAdd, x, y => pure (x + y)
  | wrapSub, x, y => pure (x - y)
  | wrapMul, x, y => pure (x * y)
  | bitAnd, x, y => pure (x &&& y)
  | bitOr, x, y => pure (x ||| y)
  | bitXor, x, y => pure (x ^^^ y)
  -- A shift from the width on is zero; tested first, so that a test can
  -- compute it for any amount.
  | shl, x, y => pure (if y.toNat < 256 * (k + 2) then x <<< y.toNat else 0)
  | shr, x, y => pure (x >>> y.toNat)
  | lt, x, y => pure (decide (x < y))
  | le, x, y => pure (decide (x ≤ y))
  | quotient, x, y =>
    if y = 0 then throw (.panic 0x12)
    else if x.toNat / y.toNat < 2 ^ 256 then pure (BitVec.ofNat 256 (x.toNat / y.toNat))
    else throw (.panic 0x11)

end WideOp

namespace SignedOp

/-- Whether an operation never fails. -/
def total : SignedOp n b c → Bool
  | add | sub | mul | div | mod => false
  | _ => true

/-- What an operation computes, or its failure.  Checked arithmetic is
exact on `Int`; a quotient rounds toward zero (`Int.tdiv`) and a remainder
has the dividend's sign (`BitVec.srem`). -/
def eval : SignedOp n b c → (Ty.int n).denote → b.denote → Except Failure c.denote
  | add, x, y => (Integer.int n).exact (x.toInt + y.toInt)
  | sub, x, y => (Integer.int n).exact (x.toInt - y.toInt)
  | mul, x, y => (Integer.int n).exact (x.toInt * y.toInt)
  | div, x, y =>
    if y = 0 then throw (.panic 0x12) else (Integer.int n).exact (x.toInt.tdiv y.toInt)
  | mod, x, y => if y = 0 then throw (.panic 0x12) else pure (x.srem y)
  | wrapAdd, x, y => pure (x + y)
  | wrapSub, x, y => pure (x - y)
  | wrapMul, x, y => pure (x * y)
  | bitAnd, x, y => pure (x &&& y)
  | bitOr, x, y => pure (x ||| y)
  | bitXor, x, y => pure (x ^^^ y)
  -- Bounded by the width first, so that a test can compute any amount: a
  -- shift from the width on is all zeros, or all copies of the sign.
  | shl, x, y => pure (if y.toNat < n.val then x <<< y.toNat else 0)
  | shr, x, y => pure (x.sshiftRight (min y.toNat n.val))
  | lt, x, y => pure (x.slt y)
  | le, x, y => pure (x.sle y)

end SignedOp

namespace BinOp

/-- Whether an operation never fails. -/
def total : BinOp a b c → Bool
  | add | sub | mul | div | mod | chunk | item | index => false
  | wide op => op.total
  | signed op => op.total
  | _ => true

/-- What an operation computes, or its failure. -/
def eval : BinOp a b c → a.denote → b.denote → Except Failure c.denote
  | add (n := n), x, y =>
    if x.toNat + y.toNat < 2 ^ n.val then pure (x + y) else throw (.panic 0x11)
  | sub, x, y => if y.toNat ≤ x.toNat then pure (x - y) else throw (.panic 0x11)
  | mul (n := n), x, y =>
    if x.toNat * y.toNat < 2 ^ n.val then pure (x * y) else throw (.panic 0x11)
  | div, x, y => if y = 0 then throw (.panic 0x12) else pure (x / y)
  | mod, x, y => if y = 0 then throw (.panic 0x12) else pure (x % y)
  | wrapAdd, x, y => pure (x + y)
  | wrapSub, x, y => pure (x - y)
  | wrapMul, x, y => pure (x * y)
  | bitAnd, x, y => pure (x &&& y)
  | bitOr, x, y => pure (x ||| y)
  | bitXor, x, y => pure (x ^^^ y)
  -- Bounded by the width first, so that a test can compute any amount.
  | shl (n := n), x, y => pure (if y.toNat < n.val then x <<< y.toNat else 0)
  | shr, x, y => pure (x >>> y.toNat)
  | lt, x, y => pure (decide (x < y))
  | le, x, y => pure (decide (x ≤ y))
  | eq, x, y => pure (decide (x = y))
  | chunk, xs, i =>
    match (Bytes.pack xs)[i.toNat]? with
    | some x => pure x
    | none => throw (.panic 0x32)
  | concat, x, y => pure (x ++ y)
  | item, xs, i =>
    match xs[i.toNat]? with
    | some x => pure x
    | none => throw (.panic 0x32)
  | snoc, xs, x => pure (xs ++ [x])
  | index, xs, i =>
    match xs.1[i.toNat]? with
    | some x => pure x
    | none => throw (.panic 0x32)
  | wide op, x, y => op.eval x y
  | signed op, x, y => op.eval x y

end BinOp

namespace Expr

/-- Whether an expression never fails, whatever its variables are. -/
def total : Expr V τ → Bool
  | var _ | const _ | env _ => true
  | un op x => op.total && x.total
  | bin op x y => op.total && x.total && y.total
  | cons x y | set _ x y => x.total && y.total
  | get _ x | envHash _ x => x.total
  | update .. => false
  | and x y | or x y => x.total && y.total
  | ite c t e => c.total && t.total && e.total

/-- The value of an expression whose variables are values, in a context. -/
def eval : Expr Ty.denote τ → Context → Except Failure τ.denote
  | var x, _ => pure x
  | const v, _ => pure v
  | env v, c => pure (v.eval c)
  | envHash op x, c => do return op.eval c.toEnv (← x.eval c)
  | un op x, c => do op.eval (← x.eval c)
  | bin op x y, c => do
    let a ← x.eval c
    let b ← y.eval c
    op.eval a b
  | cons x y, c => do return (← x.eval c, ← y.eval c)
  | get m x, c => do return Values.get m (← x.eval c)
  | set m x y, c => do return Values.set m (← x.eval c) (← y.eval c)
  | update (n := n) xs i x, c => do
    let vs ← xs.eval c
    let j ← i.eval c
    let v ← x.eval c
    if h : j.toNat < n then return ⟨vs.1.set j.toNat v, by simp [vs.2]⟩
    else throw (.panic 0x32)
  | and x y, c => do if ← x.eval c then y.eval c else pure false
  | or x y, c => do if ← x.eval c then pure true else y.eval c
  | ite b t e, c => do if ← b.eval c then t.eval c else e.eval c

end Expr
end Omegyu
