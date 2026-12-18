import Omegyu.Compile.Lower.Basic

/-!
# Integers wider than a word

A wide integer is its limbs, the most significant first, and an operation
on it is code on the limbs.  Sums and differences carry and borrow from the
least significant limb up.  A product adds, column by column, the low and
high words of the products of limbs, each of 512 bits by `mulmod` and
`mul`; a checked one fails when a product of limbs or a carry reaches the
width.  Comparisons go from the most significant limb down.  A shift by a
word moves whole limbs by its high bits, chosen by comparisons, and bits by
its low byte.

Division by a divisor whose high limbs are zero goes limb by limb from the
top, each step a division of 512 bits by a word, which is exact
(`step`).  A larger divisor is divided one bit a turn, a turn for each bit
below the top limb of the dividend: about 150 gas a turn.

Steps are bound to variables as they are built (`Build`), so that a limb
used twice is computed once; the optimiser folds what is known.
-/

namespace Omegyu.Compile.Wide

/-- Straight-line code under construction: the bindings made so far. -/
abbrev Build := StateT (Array (Ir.Var × Ir.Expr)) LowerM

/-- Names an expression, unless it is atomic. -/
def name (e : Ir.Expr) : Build Ir.Expr := do
  if atomic e then return e
  let v ← freshVar
  modify (·.push (v, e))
  return .var v

/-- The bindings built, then the code that follows from what they give. -/
def Build.code {α : Type} (m : Build α) (rest : α → LowerM Ir.Code) : LowerM Ir.Code := do
  let (a, bindings) ← m.run #[]
  let code ← rest a
  return bindings.foldr (fun (v, e) rest => .let_ v e rest) code

/-- Whether an expression is the constant zero. -/
def isZero : Ir.Expr → Bool
  | .lit w => w == 0
  | _ => false

/-- The word of all ones, `2 ^ 256 - 1`. -/
def ones : Ir.Expr := .lit (~~~0)

/-- Whether any word is not zero. -/
def anyOf : List Ir.Expr → Ir.Expr
  | [] => lit 0
  | [x] => x
  | x :: xs => .bin .or x (anyOf xs)

/-- Both words are not zero. -/
def bothNonzero (a b : Ir.Expr) : Ir.Expr := .un .iszero (.bin .or (.un .iszero a) (.un .iszero b))

/-! ## Sums, differences and comparisons -/

/-- The sum of limbs, the least significant first, plus a carry of 0 or 1;
and the carry out. -/
def sum (carry : Ir.Expr) : List Ir.Expr → List Ir.Expr → Build (List Ir.Expr × Ir.Expr)
  | x :: xs, y :: ys => do
    let x ← name x
    let t ← name (.bin .add x y)
    -- `x + y` wrapped when it is below `x`.
    let c ← name (.bin .lt t x)
    if isZero carry then
      let (rest, out) ← sum c xs ys
      return (t :: rest, out)
    else
      let s ← name (.bin .add t carry)
      -- Adding the carry wrapped when the sum is below `t`; then `t` was
      -- all ones, and `x + y` did not wrap.
      let (rest, out) ← sum (← name (.bin .or c (.bin .lt s t))) xs ys
      return (s :: rest, out)
  | _, _ => return ([], carry)

/-- The difference of limbs, the least significant first, minus a borrow of
0 or 1; and the borrow out. -/
def difference (borrow : Ir.Expr) : List Ir.Expr → List Ir.Expr →
    Build (List Ir.Expr × Ir.Expr)
  | x :: xs, y :: ys => do
    let x ← name x
    let y ← name y
    let d ← name (.bin .sub x y)
    let b ← name (.bin .lt x y)
    if isZero borrow then
      let (rest, out) ← difference b xs ys
      return (d :: rest, out)
    else
      let e ← name (.bin .sub d borrow)
      -- Taking the borrow wrapped only when `d` is zero; then `x - y` did
      -- not.
      let (rest, out) ← difference (← name (.bin .or b (.bin .lt d borrow))) xs ys
      return (e :: rest, out)
  | _, _ => return ([], borrow)

/-- Whether the first number is below the second, given by limbs, the most
significant first, each atomic. -/
def less : List Ir.Expr → List Ir.Expr → Ir.Expr
  | [x], [y] => .bin .lt x y
  | x :: xs, y :: ys => .bin .or (.bin .lt x y) (.bin .and (.bin .eq x y) (less xs ys))
  | _, _ => lit 0

/-! ## Products -/

/-- The product of two atomic words: its low word, and its high word when
asked for.  `mulmod` by `2 ^ 256 - 1` and `mul` give the product modulo two
coprime numbers, from which the high word follows. -/
def product (a b : Ir.Expr) (high : Bool) : Build (Ir.Expr × Ir.Expr) := do
  let lo ← name (.bin .mul a b)
  if !high then return (lo, lit 0)
  let mm ← name (.tern .mulmod a b ones)
  let hi ← name (.bin .sub (.bin .sub mm lo) (.bin .lt mm lo))
  return (lo, hi)

/-- Adds atomic words to a column's word, counting the carries out of it. -/
def column (acc carries : Ir.Expr) : List Ir.Expr → Build (Ir.Expr × Ir.Expr)
  | [] => return (acc, carries)
  | t :: ts => do
    if isZero acc then column t carries ts
    else
      let s ← name (.bin .add acc t)
      let carry : Ir.Expr := .bin .lt s acc
      column s (← name (if isZero carries then carry else .bin .add carries carry)) ts

/-- The product of limbs, the least significant first, modulo the width;
and a word that is not zero when the product reaches the width, if
`checked`.  Products of a limb that is the constant zero are left out. -/
def multiply (checked : Bool) (xs ys : List Ir.Expr) : Build (List Ir.Expr × Ir.Expr) := do
  let n := xs.length
  let xs ← xs.mapM name
  let ys ← ys.mapM name
  let mut terms : Array (List Ir.Expr) := Array.replicate n []
  let mut overflow : List Ir.Expr := []
  for i in List.range n do
    for j in List.range n do
      let a := xs.getD i (lit 0)
      let b := ys.getD j (lit 0)
      if isZero a || isZero b then continue
      if i + j ≥ n then
        if checked then overflow := bothNonzero a b :: overflow
      else
        let inside := i + j + 1 < n
        let (lo, hi) ← product a b (inside || checked)
        terms := terms.modify (i + j) (· ++ [lo])
        if inside then terms := terms.modify (i + j + 1) (· ++ [hi])
        else if checked then overflow := hi :: overflow
  let mut carry := lit 0
  let mut limbs : List Ir.Expr := []
  for c in List.range n do
    let (word, carries) ← column carry (lit 0) terms[c]!
    limbs := limbs ++ [word]
    carry := carries
  return (limbs, anyOf (carry :: overflow))

/-! ## Shifts -/

/-- A shift by a word: the limbs moved by its high bits, chosen by
comparing them with each distance, then the bits moved by its low byte.
Both from the limbs, the least significant first; `left` moves towards the
most significant. -/
def shift (left : Bool) (xs : List Ir.Expr) (amount : Ir.Expr) : Build (List Ir.Expr) := do
  let n := xs.length
  let xs ← xs.mapM name
  let amount ← name amount
  let limbs ← name (.bin .shr (lit 8) amount)
  let bits ← name (.bin .and amount (lit 255))
  -- A shift by 256 bits gives zero, which is right when `bits` is zero.
  let back ← name (.bin .sub (lit 256) bits)
  let at' ← (List.range n).mapM fun d => name (.bin .eq limbs (lit d))
  -- Limb `i` after the limbs move: the limb `d` away for the distance `d`.
  let moved ← (List.range n).mapM fun i =>
    let sources := if left then (List.range (i + 1)).map fun d => (d, i - d)
      else (List.range (n - i)).map fun d => (d, i + d)
    name (anyOf (sources.map fun (d, t) => .bin .mul (at'.getD d (lit 0)) (xs.getD t (lit 0))))
  (List.range n).mapM fun i =>
    if left then
      let below := if i = 0 then lit 0 else .bin .shr back (moved.getD (i - 1) (lit 0))
      name (.bin .or (.bin .shl bits (moved.getD i (lit 0))) below)
    else
      let above := if i + 1 = n then lit 0 else .bin .shl back (moved.getD (i + 1) (lit 0))
      name (.bin .or (.bin .shr bits (moved.getD i (lit 0))) above)

/-! ## Division -/

/-- What every exact division by a divisor shares: the largest power of two
dividing it, `2 ^ 256` divided by that power, and the inverse modulo
`2 ^ 256` of the odd divisor that is left. -/
structure Exact where
  twos : Ir.Expr
  flip : Ir.Expr
  inverse : Ir.Expr

/-- What exact division by an atomic nonzero word shares. -/
def exact (d : Ir.Expr) : Build Exact := do
  let twos ← name (.bin .and d (.bin .sub (lit 0) d))
  let odd ← name (.bin .div d twos)
  -- `(2 ^ 256 - twos) / twos + 1`, which wraps to zero for `twos = 1`.
  let flip ← name (.bin .add (.bin .div (.bin .sub (lit 0) twos) twos) (lit 1))
  -- Right in the low four bits, since `odd * odd = 1` modulo 8; each
  -- Newton step doubles the bits that are right, so six reach 256.
  let mut inverse ← name (.bin .xor (.bin .mul (lit 3) odd) (lit 2))
  for _ in List.range 6 do
    inverse ← name (.bin .mul inverse (.bin .sub (lit 2) (.bin .mul odd inverse)))
  return { twos, flip, inverse }

/-- The quotient of `high * 2 ^ 256 + low` by an atomic word `d`, given its
remainder `rem` and that `high < d`, so that the quotient fits a word.  The
number less its remainder is the quotient times `d`, held in two words
without loss; divided by the power of two in `d` it is the quotient times
the odd part, modulo `2 ^ 256`, and the inverse of the odd part gives the
quotient, which is below `2 ^ 256`. -/
def step (e : Exact) (high low rem : Ir.Expr) : Build Ir.Expr := do
  let lo ← name (.bin .sub low rem)
  let hi := Ir.Expr.bin .sub high (.bin .lt low rem)
  -- `lo` is a multiple of `twos`, so the shifted words do not overlap.
  let shifted ← name (.bin .or (.bin .div lo e.twos) (.bin .mul hi e.flip))
  name (.bin .mul shifted e.inverse)

/-- `2 ^ 256` modulo an atomic nonzero word. -/
def wrapped (d : Ir.Expr) : Build Ir.Expr := name (.bin .mod (.bin .sub (lit 0) d) d)

/-- The remainder of `high * 2 ^ 256 + low` by an atomic nonzero word, where
`base` is `2 ^ 256` modulo it. -/
def remainder (base d high low : Ir.Expr) : Build Ir.Expr :=
  name (.tern .addmod (.tern .mulmod high base d) low d)

/-- The quotient, if asked for, and the remainder of limbs, the most
significant first, by an atomic nonzero word: from the top limb down, each
step divides the remainder so far and the next limb, which fits a word
since the remainder is below the divisor. -/
def byWord (quotient : Bool) (xs : List Ir.Expr) (d : Ir.Expr) :
    Build (List Ir.Expr × Ir.Expr) := do
  match xs with
  | [] => return ([], lit 0)
  | top :: rest =>
    let top ← name top
    let r ← name (.bin .mod top d)
    if rest.isEmpty then return ([.bin .div top d], r)
    let base ← wrapped d
    let e ← if quotient then some <$> exact d else pure none
    let mut r := r
    let mut qs : List Ir.Expr := [.bin .div top d]
    for low in rest do
      let low ← name low
      let rem ← remainder base d r low
      if let some e := e then qs := qs ++ [← step e r low rem]
      r := rem
    return (qs, r)

/-- Limbs, the most significant first, moved up a bit: each takes the top
bit of the limb below it, and the last the top bit of `fill`. -/
def moved (ws : List Ir.Expr) (fill : Ir.Expr) : List Ir.Expr :=
  (ws.zip (ws.drop 1 ++ [fill])).map fun (w, below) =>
    .bin .or (.bin .shl (lit 1) w) (.bin .shr (lit 255) below)

/-- One turn of division a bit at a time: the remainder so far and the
dividend's limbs not yet brought down, the quotient's bits entering at the
bottom, both the most significant first.  Both move up a bit; where the
remainder then reaches the divisor, the divisor is taken from it and the
quotient's bit is one.  The remainder was below the divisor, so taking it
once is enough.  It is at most the number the bits brought down make,
below half the width in every turn, so moved up it stays below the width. -/
def turn (ys r z : List Ir.Expr) (next : List Ir.Expr → LowerM Ir.Code) :
    LowerM Ir.Code := do
  let shifted : Build (Ir.Expr × List Ir.Expr × List Ir.Expr × Ir.Expr) := do
    let r ← r.mapM name
    let z ← z.mapM name
    let r' ← (moved r (z.headD (lit 0))).mapM name
    let z' ← (moved z (lit 0)).mapM name
    let taken ← name (.un .iszero (less r' ys))
    return (taken, r', z', z'.getLastD (lit 0))
  shifted.code fun (taken, r', z', bottom) => do
    let kept := z'.dropLast
    let subtracted ← (difference (lit 0) r'.reverse ys.reverse).code fun (rem, _) =>
      next (rem.reverse ++ kept ++ [.bin .or bottom (lit 1)])
    return .branch taken subtracted (← next (r' ++ z'))

/-- The quotient or the remainder of atomic limbs, the most significant
first, by atomic limbs whose high ones are not all zero, a bit at a time.
The divisor is at least `2 ^ 256`, so the remainder stays below it while
the top limb of the dividend comes down: that limb is the remainder to start
with, and a turn is made for each bit of the other limbs. -/
def bitwise (quotient : Bool) (xs ys : List Ir.Expr) (use : Use) : LowerM Ir.Code := do
  let n := xs.length
  let r := List.replicate (n - 1) (lit 0) ++ [xs.headD (lit 0)]
  let z := xs.drop 1 ++ [lit 0]
  repeated (lit (256 * (n - 1))) (r ++ z)
    (fun _ state continue_ => turn ys (state.take n) (state.drop n) continue_)
    fun state => use (if quotient then state.drop n else state.take n)

/-- The quotient or the remainder of limbs, the most significant first;
a zero divisor fails with Solidity's panic. -/
def divide (quotient : Bool) (xs ys : List Ir.Expr) (use : Use) : LowerM Ir.Code :=
  namedAll xs fun xs => namedAll ys fun ys => do
    let n := xs.length
    let high := ys.dropLast
    let d := ys.getLastD (lit 0)
    let byLimb (use : Use) : LowerM Ir.Code :=
      (byWord quotient xs d).code fun (qs, r) =>
        use (if quotient then qs else List.replicate (n - 1) (lit 0) ++ [r])
    let divided ←
      if high.all isZero then byLimb use
      else merge n use false fun use _ => do
        return .branch (anyOf high) (← bitwise quotient xs ys use) (← byLimb use)
    return .branch (anyOf ys) divided (.panic 0x12)

/-- The quotient of limbs, the most significant first, by a word, which
fails for a zero divisor and when it does not fit a word: when the limbs
above the lowest make a number not below the divisor.  A product below
`2 ^ 256` is divided at once. -/
def byOne (xs : List Ir.Expr) (d : Ir.Expr) (use : Use) : LowerM Ir.Code :=
  namedAll xs fun xs => named d fun d => do
    let higher := xs.take (xs.length - 2)
    let high := xs.getD (xs.length - 2) (lit 0)
    let low := xs.getLastD (lit 0)
    let divided ← merge 1 use false fun use _ => do
      let full ← (do
          let base ← wrapped d
          step (← exact d) high low (← remainder base d high low)).code fun q => use [q]
      return .branch high full (← use [.bin .div low d])
    let fits := Ir.Expr.bin .and (.un .iszero (anyOf higher)) (.bin .lt high d)
    return .branch d (.branch fits divided (.panic 0x11)) (.panic 0x12)

/-- Gives limbs, the least significant first, to what uses them the most
significant first; when `checked`, fails with an overflow first where
`overflow` is not zero. -/
def ending (checked : Bool) (limbs : List Ir.Expr) (overflow : Ir.Expr) (use : Use) :
    LowerM Ir.Code := do
  if checked then return .branch overflow (.panic 0x11) (← use limbs.reverse)
  else use limbs.reverse

/-- The code of an operation on a wide integer, given the leaves of its
operands and what uses the leaves of its result. -/
def binOp : WideOp k b c → List Ir.Expr → List Ir.Expr → Use → LowerM Ir.Code
  | .add, xs, ys, use =>
    (sum (lit 0) xs.reverse ys.reverse).code fun (s, carry) => ending true s carry use
  | .wrapAdd, xs, ys, use =>
    (sum (lit 0) xs.reverse ys.reverse).code fun (s, carry) => ending false s carry use
  | .sub, xs, ys, use =>
    (difference (lit 0) xs.reverse ys.reverse).code fun (d, borrow) => ending true d borrow use
  | .wrapSub, xs, ys, use =>
    (difference (lit 0) xs.reverse ys.reverse).code fun (d, borrow) => ending false d borrow use
  | .mul, xs, ys, use =>
    (multiply true xs.reverse ys.reverse).code fun (p, over) => ending true p over use
  | .wrapMul, xs, ys, use =>
    (multiply false xs.reverse ys.reverse).code fun (p, over) => ending false p over use
  | .div, xs, ys, use => divide true xs ys use
  | .mod, xs, ys, use => divide false xs ys use
  | .bitAnd, xs, ys, use => use (List.zipWith (.bin .and) xs ys)
  | .bitOr, xs, ys, use => use (List.zipWith (.bin .or) xs ys)
  | .bitXor, xs, ys, use => use (List.zipWith (.bin .xor) xs ys)
  | .shl, xs, ys, use => do
    (shift true xs.reverse (← oneWord "a shift" ys)).code fun r => use r.reverse
  | .shr, xs, ys, use => do
    (shift false xs.reverse (← oneWord "a shift" ys)).code fun r => use r.reverse
  | .lt, xs, ys, use => namedAll xs fun xs => namedAll ys fun ys => use [less xs ys]
  | .le, xs, ys, use =>
    namedAll xs fun xs => namedAll ys fun ys => use [.un .iszero (less ys xs)]
  | .quotient, xs, ys, use => do byOne xs (← oneWord "a divisor" ys) use

/-- Largest counter or selector used by the generated code. A column
contains up to n low words and n - 1 high words. Division starts with
the highest limb already in the remainder. Shifts select a distance in
limbs from zero through n - 1. -/
def maxCounter : WideOp k b c → Nat
  | .mul | .wrapMul => 2 * (k + 2) - 1
  | .div | .mod => 256 * (k + 1)
  | .shl | .shr => k + 1
  | .add | .sub | .wrapAdd | .wrapSub | .bitAnd | .bitOr | .bitXor
  | .lt | .le | .quotient => 0

/-- Reject an unrepresentable counter before generating the operation. -/
def lower (op : WideOp k b c) (xs ys : List Ir.Expr) (use : Use) : LowerM Ir.Code :=
  if maxCounter op < 2 ^ 256 then binOp op xs ys use
  else throw "wide integer operation needs a counter larger than one word"

end Omegyu.Compile.Wide
