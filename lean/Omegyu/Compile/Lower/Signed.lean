import Omegyu.Compile.Lower.Wide

/-!
# Signed integers, and conversions between integers

A signed integer of `n` bits is one word: its value in two's complement,
sign-extended to 256 bits (`signExtended`).  So `slt`, `sdiv`, `smod` and
`sar` read it as it is, and equal values have equal words.

A checked operation computes in the word and fails with Solidity's panic
when the result is out of range.  Below 256 bits the operands are at most
`2 ^ 255` apart from zero, so a sum, a difference, a quotient and a product
of at most 128 bits each are the exact integer in the word: such a result
is in range exactly when the word is the sign extension of its low `n` bits
(`outside`).  At 256 bits, and for a larger product, the result can wrap,
and each check below says why it sees that.

A conversion between integer types works on the leaves: an unsigned
integer is its value, a wide one its limbs, the most significant first.
-/

namespace Omegyu.Compile.Signed

/-- Not zero when a word is not a signed integer of `n` bits below 256, a
word that is the exact result of an operation. -/
def outside (n : Nat) (w : Ir.Expr) : Ir.Expr := .bin .xor w (signExtended n w)

/-- The word of the least signed integer of `n` bits, `-2 ^ (n - 1)`. -/
def least (n : Nat) : Ir.Expr := .lit (BitVec.ofInt 256 (-2 ^ (n - 1)))

/-- The greatest signed integer of `n` bits, `2 ^ (n - 1) - 1`, and 0 at no
bits. -/
def greatest (n : Nat) : Ir.Expr := if n = 0 then lit 0 else lit (2 ^ (n - 1) - 1)

/-- The word of all ones, -1. -/
def ones : Ir.Expr := .lit (~~~0)

/-- Names a result that is exact in the word, and gives it to what uses it
unless it is out of the range of `n` bits. -/
def ranged (n : Nat) (r : Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code :=
  named r fun r => do return .branch (outside n r) (.panic 0x11) (← use r)

/-- The negation of a signed integer of `n` bits: only the least has none
in range. -/
def neg (n : Nat) (x : Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code :=
  if n = 0 then use (lit 0)
  else named x fun x => do
    return .branch (.bin .eq x (least n)) (.panic 0x11) (← use (.bin .sub (lit 0) x))

/-- The code of an operation on a signed integer, given what uses its
result. -/
def binOp : SignedOp n b c → Ir.Expr → Ir.Expr → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code
  | .add, x, y, use =>
    if n.val < 256 then ranged n.val (.bin .add x y) use
    else
      -- Without wrapping, the sum is below `x` exactly when `y` is
      -- negative; a wrap moves it by `2 ^ 256`, more than `y` is apart
      -- from zero, to the other side of `x`.
      named x fun x => named y fun y => do
        let s ← freshVar
        let wrapped := Ir.Expr.bin .xor (.bin .slt (.var s) x) (.bin .slt y (lit 0))
        return .let_ s (.bin .add x y) (.branch wrapped (.panic 0x11) (← use (.var s)))
  | .sub, x, y, use =>
    if n.val < 256 then ranged n.val (.bin .sub x y) use
    else
      -- As for a sum: without wrapping the difference is below `x`
      -- exactly when `y` is positive.
      named x fun x => named y fun y => do
        let d ← freshVar
        let wrapped := Ir.Expr.bin .xor (.bin .slt (.var d) x) (.bin .sgt y (lit 0))
        return .let_ d (.bin .sub x y) (.branch wrapped (.panic 0x11) (← use (.var d)))
  | .mul, x, y, use =>
    if n.val ≤ 128 then ranged n.val (.bin .mul x y) use
    else
      -- A product that wrapped differs from `x * y` by a nonzero multiple
      -- of `2 ^ 256`, more than `|x|`, so its quotient by `x`, rounded
      -- toward zero, is not `y` (Solidity's test).  `sdiv` only misreads
      -- the least word divided by -1, which a product reaches when `x` is
      -- negative and `y` the least, a product that always overflows.
      named x fun x => named y fun y => do
        let p ← freshVar
        let product : Ir.Expr := .var p
        let divides := Ir.Expr.bin .or (.un .iszero x) (.bin .eq y (.bin .sdiv product x))
        let wrapped : Ir.Expr :=
          if n.val < 256 then .bin .or (.un .iszero divides) (outside n.val product)
          else .bin .or (.bin .and (.bin .slt x (lit 0)) (.bin .eq y (least 256)))
            (.un .iszero divides)
        return .let_ p (.bin .mul x y) (.branch wrapped (.panic 0x11) (← use product))
  | .div, x, y, use =>
    named y fun y => do
      let quotient : LowerM Ir.Code :=
        if n.val < 256 then ranged n.val (.bin .sdiv x y) use
        else
          -- Only the least value divided by -1 is out of range.
          named x fun x => do
            let over := Ir.Expr.bin .and (.bin .eq x (least 256)) (.bin .eq y ones)
            return .branch over (.panic 0x11) (← use (.bin .sdiv x y))
      return .branch y (← quotient) (.panic 0x12)
  | .mod, x, y, use =>
    named y fun y => return .branch y (← use (.bin .smod x y)) (.panic 0x12)
  | .wrapAdd, x, y, use => use (signExtended n.val (.bin .add x y))
  | .wrapSub, x, y, use => use (signExtended n.val (.bin .sub x y))
  | .wrapMul, x, y, use => use (signExtended n.val (.bin .mul x y))
  -- Bits of sign-extended words are sign-extended bits.
  | .bitAnd, x, y, use => use (.bin .and x y)
  | .bitOr, x, y, use => use (.bin .or x y)
  | .bitXor, x, y, use => use (.bin .xor x y)
  | .shl, x, y, use => use (signExtended n.val (.bin .shl y x))
  | .shr, x, y, use => use (.bin .sar y x)
  | .lt, x, y, use => use (.bin .slt x y)
  | .le, x, y, use => use (.un .iszero (.bin .sgt x y))

/-! ## Conversions -/

/-- The low word of an integer's leaves. -/
def low (ws : List Ir.Expr) : Ir.Expr := ws.getLastD (lit 0)

/-- The complement of an integer's leaves; it keeps a signed one
sign-extended. -/
def complement : Integer a → List Ir.Expr → Use → LowerM Ir.Code
  | .uint n, ws, use => use [mask n.val (.un .not (low ws))]
  | .int n, ws, use => use [if n.val = 0 then lit 0 else .un .not (low ws)]
  | .wide _, ws, use => use (ws.map (.un .not))

/-- The leaves of an integer in an integer type, modulo its width: the low
word masked or sign-extended, or limbs extended with zeros or with the
sign. -/
def cast : Integer a → Integer b → List Ir.Expr → Use → LowerM Ir.Code
  | .uint n, .uint m, ws, use => use [if m.val < n.val then mask m.val (low ws) else low ws]
  | .int _, .uint m, ws, use | .wide _, .uint m, ws, use => use [mask m.val (low ws)]
  | .uint n, .int m, ws, use =>
    use [if n.val < m.val then low ws else signExtended m.val (low ws)]
  | .int n, .int m, ws, use => use [if n.val ≤ m.val then low ws else signExtended m.val (low ws)]
  | .wide _, .int m, ws, use => use [signExtended m.val (low ws)]
  | .uint _, .wide k, ws, use => use (List.replicate (k + 1) (lit 0) ++ [low ws])
  | .int _, .wide k, ws, use =>
    named (low ws) fun w => named (.bin .sar (lit 255) w) fun sign =>
      use (List.replicate (k + 1) sign ++ [w])
  | .wide j, .wide k, ws, use =>
    use (if j ≤ k then List.replicate (k - j) (lit 0) ++ ws else ws.drop (j - k))

/-- Not zero when an unsigned word or the low limb is above a bound, if it
can be. -/
def above (w : Ir.Expr) (bound : Ir.Expr) : Ir.Expr := .bin .gt w bound

/-- The leaves of an integer in an integer type, failing with an overflow
when the type does not hold it, the test `bad`; when it holds it, the
leaves are the integer's own words, padded or trimmed.  Words are compared
unsigned, so a negative word is above every bound of fewer than 256 bits. -/
def fit (s : Integer a) (t : Integer b) (ws : List Ir.Expr) (use : Use) : LowerM Ir.Code :=
  namedAll ws fun ws => do
    let w := low ws
    let high := Wide.anyOf ws.dropLast
    let (bad, leaves) : Option Ir.Expr × List Ir.Expr := match s, t with
      | .uint n, .uint m =>
        (if n.val ≤ m.val then none else some (above w (lit (2 ^ m.val - 1))), [w])
      | .int _, .uint m =>
        (some (if m.val < 256 then above w (lit (2 ^ m.val - 1)) else .bin .slt w (lit 0)), [w])
      | .wide _, .uint m =>
        (some (if m.val < 256 then .bin .or high (above w (lit (2 ^ m.val - 1))) else high), [w])
      | .uint n, .int m => (if n.val < m.val then none else some (above w (greatest m.val)), [w])
      | .int n, .int m => (if n.val ≤ m.val then none else some (outside m.val w), [w])
      | .wide _, .int m => (some (.bin .or high (above w (greatest m.val))), [w])
      | .uint _, .wide k => (none, List.replicate (k + 1) (lit 0) ++ [w])
      | .int _, .wide k => (some (.bin .slt w (lit 0)), List.replicate (k + 1) (lit 0) ++ [w])
      | .wide j, .wide k =>
        if j ≤ k then (none, List.replicate (k - j) (lit 0) ++ ws)
        else (some (Wide.anyOf (ws.take (j - k))), ws.drop (j - k))
    match bad with
    | none => use leaves
    | some bad => return .branch bad (.panic 0x11) (← use leaves)

end Omegyu.Compile.Signed
