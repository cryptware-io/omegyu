import Tests.Stateful
import Omegyu.Std.Crypto.Precompile.CurveLaw

/-! # Native curve probes with known outputs and runtime arguments -/

namespace Tests.Curves

open Omegyu Omegyu.Dsl Omegyu.Std.Precompile

structure ICurves where
  bnAdd (x y : U256) : View Bool
  bnMul (k : U256) : View Bool
  bnPairing : View Bool
  g1Add : View Bool
  g1Msm (k : U256) : View Bool
  g2Add : View Bool
  g2Msm (k : U256) : View Bool
  pairing : View Bool
  mapFp : View Bool
  mapFp2 : View Bool
  deriving Interface

variable {V : Ty → Type}

def twice (p : BN254.G1 V) : Expr V .bool :=
  p.x == 0x030644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd3 &&
    p.y == 0x15ed738c0e0a7c92e7845f96b2ae9c0a68a6a449e3538fc7ff3ebf7a5a18a2c4

open BLS12381

def zero : Fp V := Field.Expr.mk 0 0
def ext : Fp2 V := Extension.Expr.mk zero zero
def p1 : G1 V := Point.Expr.mk zero zero
def p2 : G2 V := Point.Expr.mk ext ext

def empty (a : Fp V) := a.high == 0 && a.low == 0
def inf1 (p : G1 V) := empty p.x && empty p.y
def emptyExt (a : Fp2 V) := empty a.c0 && empty a.c1
def inf2 (p : G2 V) := emptyExt p.x && emptyExt p.y

def impl : ICurves.Impl where
  bnAdd x y := do return twice (← BN254.add ⟨x, y⟩ ⟨1, 2⟩)
  bnMul k := do return twice (← BN254.mul ⟨1, 2⟩ k)
  bnPairing := BN254.pairing []
  g1Add := do return inf1 (← g1Add p1 p1)
  g1Msm k := do return inf1 (← g1Msm [(p1, k)])
  g2Add := do return inf2 (← g2Add p2 p2)
  g2Msm k := do return inf2 (← g2Msm [(p2, k)])
  pairing := pairing [(p1, p2)]
  mapFp := do return (inf1 (← mapFp zero)).not
  mapFp2 := do return (inf2 (← mapFp2 ext)).not

def contract := impl.module.deployed "Curves"

end Tests.Curves
