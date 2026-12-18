import Omegyu.Data.Word

/-!
# Pure curve primitives

An outer `none` means no answer. A negative membership test, a false pairing
and an unrecoverable signature are ordinary answers. The caller supplies
the mathematics of each primitive. Lean checks the wire sizes and requires
evidence of membership before composing group operations.
-/

namespace Omegyu.Crypto

inductive Curve where
  | bn254 | bls381

inductive Group where
  | g1 | g2

/-- Uncompressed BN254 and compressed BLS12-381. -/
def Curve.width (c : Curve) (g : Group) : Nat :=
  (match c with | .bn254 => 64 | .bls381 => 48) * (match g with | .g1 => 1 | .g2 => 2)

/-- Arithmetic on uncompressed BLS12-381 points. Each coordinate is a
canonical 48-byte integer. Addition accepts the full curve, whereas MSM
and pairing require prime-order subgroups. -/
structure Bls where
  member : Group → Bool → ByteArray → Option Bool
  add : Group → ByteArray → ByteArray → Option ByteArray
  msm : Group → ByteArray → ByteArray → Option ByteArray
  pair : ByteArray → ByteArray → Option Bool
  map : Group → ByteArray → Option ByteArray

structure Curves where
  bls : Bls
  member : Curve → Group → ByteArray → Option Bool
  add : Curve → ByteArray → ByteArray → Option ByteArray
  mul : Curve → ByteArray → ByteArray → Option ByteArray
  pair : Curve → ByteArray → ByteArray → Option Bool
  recover : ByteArray → UInt8 → ByteArray → ByteArray → Option (Option ByteArray)

inductive Error where
  | invalid
  | unavailable

abbrev Checked := Except Error

def requireAnswer {α : Type} : Option α → Checked α
  | none => .error .unavailable
  | some a => .ok a

namespace Curves

variable (ops : Curves) (c : Curve) (g : Group)

structure Point where
  bytes : ByteArray
  width : bytes.size = c.width g
  valid : ops.member c g bytes = some true

def point (data : ByteArray) : Checked (ops.Point c g) :=
  if h : data.size = c.width g then
    match ok : ops.member c g data with
    | some true => .ok ⟨data, h, ok⟩
    | some false => .error .invalid
    | none => .error .unavailable
  else .error .invalid

variable {ops c g}

/-- A malformed result of arithmetic on valid points signals a broken
primitive. It cannot justify rejecting the caller's input. -/
private def result (ops : Curves) (c : Curve) (data : Option ByteArray) :
    Checked (ops.Point c .g1) := do
  match ops.point c .g1 (← requireAnswer data) with
  | .ok p => return p
  | .error _ => throw .unavailable

def Point.plus (a b : ops.Point c .g1) : Checked (ops.Point c .g1) :=
  result ops c (ops.add c a.bytes b.bytes)

def Point.scale (a : ops.Point c .g1) (k : U256) : Checked (ops.Point c .g1) :=
  result ops c (ops.mul c a.bytes k.toBytes)

def pairing (pairs : Array (ops.Point c .g1 × ops.Point c .g2)) : Checked Bool := do
  if pairs.isEmpty then return true
  let mut first := ByteArray.empty
  let mut second := ByteArray.empty
  for (a, b) in pairs do
    first := first ++ a.bytes
    second := second ++ b.bytes
  requireAnswer (ops.pair c first second)

end Curves
end Omegyu.Crypto
