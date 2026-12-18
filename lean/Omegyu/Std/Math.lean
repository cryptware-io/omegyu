import Omegyu.Dsl.Notation

/-!
# Arithmetic through wide integers

Operations on words whose intermediate values need more than a word, written
with the wide integers of the language.  `Std/Math/Law.lean` states what
each computes.
-/

namespace Omegyu.Std.Math

variable {V : Ty → Type}

/-- The floor of `a * b / d`, through a product of 512 bits that cannot
overflow.  It fails with Solidity's panic for a zero divisor (`0x12`) and
when the quotient does not fit a word (`0x11`). -/
def mulDiv (a b d : Expr V .u256) : Expr V .u256 :=
  .bin (.wide .quotient) (.bin (.wide .wrapMul) (a.widen : Expr V .u512) b.widen) d

/-- `a * b / d` rounded up, through 512 bits: the quotient of the product
plus `d - 1`, a sum below `2 ^ 512` for every product of two words.  It
fails as `mulDiv` does.  `d` is computed twice: name a compound divisor
first. -/
def mulDivUp (a b d : Expr V .u256) : Expr V .u256 :=
  .bin (.wide .quotient)
    (.bin (.wide .wrapAdd) (.bin (.wide .wrapMul) (a.widen : Expr V .u512) b.widen)
      (.bin (.wide .wrapSub) d.widen (.const 1))) d

/-- Compare two exact products without dividing or narrowing. -/
def mulLe (a b c d : Expr V .u256) : Expr V .bool :=
  Expr.wideLe (.bin (.wide .wrapMul) (a.widen : Expr V .u512) b.widen)
    (.bin (.wide .wrapMul) (c.widen : Expr V .u512) d.widen)

end Omegyu.Std.Math
