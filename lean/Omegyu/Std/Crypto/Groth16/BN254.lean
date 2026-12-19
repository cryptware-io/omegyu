import Omegyu.Data.BN254
import Omegyu.Std.Crypto.Groth16.Basic

/-! # BN254 operations for Groth16 -/

namespace Omegyu.Std.Groth16

open Omegyu.Dsl Precompile.BN254

namespace BN254

variable {ι : Operand} {V : Ty → Type}

def modulus : U256 := BitVec.ofNat 256 Omegyu.BN254.prime

/-- Keep coordinates from a constructed point separate. Projecting both
fields would evaluate the point twice in the generated contract. -/
def base (p : Precompile.Point.Expr U256 V) : G1 V :=
  match p with
  | .cons x (.cons y (.const _)) => ⟨x, y⟩
  | _ => ⟨p.x, p.y⟩

def twist (q : Precompile.Point.Expr Extension V) : G2 V :=
  let pair (z : Extension.Expr V) : Fp2 V := ⟨z.real, z.imaginary⟩
  ⟨pair q.x, pair q.y⟩

def validate (p : Precompile.Point.Expr U256 V) : Code V ι Unit := do
  require (base p).y < modulus else Error.revert .InvalidCoordinate

def negate : Formula [U256] U256 := fun y => if y == 0 then 0 else modulus - y

/-- EIP-196 has no batch operation. Keep intermediate sums in coordinates. -/
def accumulate (acc : G1 V) :
    List (Precompile.Point.Expr U256 V × Expr V .u256) → Code V ι (Precompile.Point.Expr U256 V)
  | [] => pure (Precompile.Point.Expr.mk acc.x acc.y)
  | (p, x) :: rest => do
    let term ← mul (base p) x
    let next ← add acc term
    accumulate next rest

end BN254

/-- Check A.y before negating it. The native encoder puts the imaginary
component first, independent of the order of the ABI fields. -/
def Curve.bn254 : Curve where
  Base := Precompile.BN254.Base
  Twist := Precompile.BN254.Twist
  baseTy := Ty.of Precompile.BN254.Base
  twistTy := Ty.of Precompile.BN254.Twist
  baseValue := inferInstance
  twistValue := inferInstance
  order := BitVec.ofNat 256 Omegyu.BN254.order
  admissible p := decide (p.y < BN254.modulus)
  validate := BN254.validate
  linear offset terms := BN254.accumulate (BN254.base offset) terms
  negate p :=
    pure (Precompile.Point.Expr.mk (F := U256) (BN254.base p).x (BN254.negate (BN254.base p).y))
  pairing pairs _ := Precompile.BN254.pairing (pairs.map fun (p, q) => (BN254.base p, BN254.twist q))

end Omegyu.Std.Groth16
