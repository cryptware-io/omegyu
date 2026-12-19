import Omegyu.Std.Crypto.Precompile.Curves

/-!
# Groth16 verification

The verification key fixes the number and order of public signals. Select
the curve at elaboration time. The handler accepts a key from immutables
or embeds a trusted key directly. The circuit and setup are assumptions.
-/

namespace Omegyu.Std.Groth16

open Omegyu.Dsl

inductive Error where
  | InvalidSignal
  | InvalidCoordinate
  deriving Errors

/-- The two ABI point types, scalar field and precompile operations.
The first point of a linear combination has coefficient one. -/
structure Curve where
  Base : Type
  Twist : Type
  baseTy : Ty
  twistTy : Ty
  baseValue : Value Base baseTy
  twistValue : Value Twist twistTy
  order : U256
  admissible : Base → Bool
  validate : {ι : Operand} → {V : Ty → Type} → Expr V baseTy → Code V ι Unit
  linear : {ι : Operand} → {V : Ty → Type} → Expr V baseTy →
    List (Expr V baseTy × Expr V .u256) → Code V ι (Expr V baseTy)
  negate : {ι : Operand} → {V : Ty → Type} → Expr V baseTy → Code V ι (Expr V baseTy)
  pairing : {ι : Operand} → {V : Ty → Type} → (pairs : List (Expr V baseTy × Expr V twistTy)) →
    pairs ≠ [] → Code V ι (Expr V .bool)

instance (c : Curve) : Value c.Base c.baseTy := c.baseValue
instance (c : Curve) : Value c.Twist c.twistTy := c.twistValue

/-- Use the same fields for the ABI, an embedded key and the DSL expressions
that read a key. The vector length fixes the public input count. -/
structure KeyData (A B : Type) (n : Nat) where
  alpha : A
  beta : B
  gamma : B
  delta : B
  offset : A
  coefficients : Vector A n
  deriving Value

abbrev Key (c : Curve) (n : Nat) := KeyData c.Base c.Twist n

structure Proof (curve : Curve) where
  a : curve.Base
  b : curve.Twist
  c : curve.Base
  deriving Value

variable {ι : Operand} {V : Ty → Type} {n : Nat}

abbrev KeyExpr (c : Curve) (n : Nat) [NeZero n] (V : Ty → Type) := KeyData.Expr c.Base c.Twist n V

abbrev KeyFields (c : Curve) (n : Nat) (V : Ty → Type) :=
  KeyData (Expr V c.baseTy) (Expr V c.twistTy) n

def embedded (c : Curve) (key : Key c n) : KeyFields c n V :=
  ⟨.const (toVal key.alpha), .const (toVal key.beta), .const (toVal key.gamma),
   .const (toVal key.delta), .const (toVal key.offset),
   Vector.ofFn fun i => .const (toVal key.coefficients[i])⟩

def supplied (c : Curve) [NeZero n] (key : KeyExpr c n V) :
    KeyFields c n V :=
  ⟨key.alpha, key.beta, key.gamma, key.delta, key.offset,
   Vector.ofFn fun i => key.coefficients[.const (BitVec.ofNat 256 i.val)]⟩

def checkSignals (order : U256) : List (Expr V .u256) → Code V ι Unit
  | [] => pure ()
  | x :: xs => do
    require x < order else Error.revert .InvalidSignal
    checkSignals order xs

def pairs (curve : Curve) (key : KeyFields curve n V) (proof : Proof.Expr curve V)
    (linear neg : Expr V curve.baseTy) : List (Expr V curve.baseTy × Expr V curve.twistTy) :=
  [(neg, proof.b), (key.alpha, key.beta), (linear, key.gamma), (proof.c, key.delta)]

/-- Reject scalar aliases before doing any group arithmetic. The linear
combination starts at the key's offset and uses every coefficient once. -/
def verify (curve : Curve) (key : KeyFields curve n V) (proof : Proof.Expr curve V)
    (inputs : Vector (Expr V .u256) n) : Code V ι (Expr V .bool) := do
  curve.validate proof.a
  checkSignals curve.order inputs.toList
  let terms := List.ofFn fun i : Fin n => (key.coefficients[i], inputs[i])
  let linear ← curve.linear key.offset terms
  let neg ← curve.negate proof.a
  curve.pairing (pairs curve key proof linear neg) (by simp [pairs])

def signals [NeZero n] (inputs : Expr V (Ty.of (Vector U256 n))) :
    Vector (Expr V .u256) n :=
  Vector.ofFn fun i => inputs[.const (BitVec.ofNat 256 i.val)]

/-- Verify with the key supplied at deployment. -/
def verifier (curve : Curve) [NeZero n] (key : KeyExpr curve n V)
    (proof : Proof.Expr curve V) (inputs : Expr V (Ty.of (Vector U256 n))) :
    Code V ι (Expr V .bool) :=
  verify curve (supplied curve key) proof (signals inputs)

/-- Embed a trusted key directly in the handler. With no public inputs,
use `verify curve (embedded curve key) proof #v[]` instead. -/
def fixed (curve : Curve) [NeZero n] (key : Key curve n) :
    Action [Proof curve, Vector U256 n] Bool :=
  fun proof inputs => verify curve (embedded curve key) proof (signals inputs)

end Omegyu.Std.Groth16
