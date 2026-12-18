import Omegyu.Compile.Law.Signed.Arith
import Omegyu.Compile.Law.Signed.Divide
import Omegyu.Compile.Law.Signed.Bits

/-!
# Every signed operation

`binOp_lands` dispatches on the operation and, for the checked sum,
difference, product and quotient, on the width that chooses their code.
-/

namespace Omegyu.Compile.Signed

open Wide (Reads Lands)

/-- The code of every signed operation of two operands lands as its
meaning: a value, or the panic of its failure. -/
theorem binOp_lands {n : Fin 257} {b c' : Ty} (op : SignedOp n b c')
    (x : (Ty.int n).denote) (y : b.denote) {xe ye : Ir.Expr}
    {use : Ir.Expr → LowerM Ir.Code} {g g' : Lowering} {code : Ir.Code}
    (built : (binOp op xe ye use).run g = .ok (code, g'))
    (rx : Reads g.nextVar xe) (ry : Reads g.nextVar ye)
    (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)
    (hx : [xe.eval c s.vars] = Ty.encode (.int n) x) (hy : [ye.eval c s.vars] = Ty.encode b y) :
    Lands use (fun r => [r]) g g' code c s m (op.eval x y) := by
  cases op with
  | add =>
    by_cases hn : n.val < 256
    · exact add_lands x y hn built rx ry c s m hx hy
    · exact add_word_lands x y hn built rx ry c s m hx hy
  | sub =>
    by_cases hn : n.val < 256
    · exact sub_lands x y hn built rx ry c s m hx hy
    · exact sub_word_lands x y hn built rx ry c s m hx hy
  | mul =>
    by_cases small : n.val ≤ 128
    · exact mul_lands x y small built rx ry c s m hx hy
    · by_cases hn : n.val < 256
      · exact mul_mid_lands x y small hn built rx ry c s m hx hy
      · exact mul_word_lands x y hn built rx ry c s m hx hy
  | div =>
    by_cases hn : n.val < 256
    · exact div_lands x y hn built rx ry c s m hx hy
    · exact div_word_lands x y hn built rx ry c s m hx hy
  | mod => exact mod_lands x y built rx ry c s m hx hy
  | wrapAdd => exact wrapAdd_lands x y built rx ry c s m hx hy
  | wrapSub => exact wrapSub_lands x y built rx ry c s m hx hy
  | wrapMul => exact wrapMul_lands x y built rx ry c s m hx hy
  | bitAnd => exact bitAnd_lands x y built rx ry c s m hx hy
  | bitOr => exact bitOr_lands x y built rx ry c s m hx hy
  | bitXor => exact bitXor_lands x y built rx ry c s m hx hy
  | shl => exact shl_lands x y built rx ry c s m hx hy
  | shr => exact shr_lands x y built rx ry c s m hx hy
  | lt => exact lt_lands x y built rx ry c s m hx hy
  | le => exact le_lands x y built rx ry c s m hx hy

end Omegyu.Compile.Signed
