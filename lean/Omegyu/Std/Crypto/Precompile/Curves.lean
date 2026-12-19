import Omegyu.Dsl.Arguments
import Omegyu.Std.Crypto.Precompile.Core

/-!
# Native curve operations

Points carry coordinates in the wire width. The native operation
validates the curve and any subgroup requirements of that operation.
Lists describe the arity at elaboration time. Their elements can all
come from calldata or from earlier operations.
-/

namespace Omegyu.Std.Precompile

open Omegyu.Dsl Internal

variable {ι : Operand} {V : Ty → Type}

structure Point (F : Type) where
  x : F
  y : F
  deriving Value

namespace Internal

/-- Concatenate in pairs to avoid repeatedly copying a growing prefix. -/
def pairUp : List (Expr V .bytes) → List (Expr V .bytes)
  | a :: b :: rest => (a ++ b) :: pairUp rest
  | xs => xs

def combine : Nat → List (Expr V .bytes) → Expr V .bytes
  | _, [] => raw []
  | _, [a] => a
  | 0, a :: b :: rest => (b :: rest).foldl (· ++ ·) a
  | fuel + 1, a :: b :: rest => combine fuel ((a ++ b) :: pairUp rest)

def join (xs : List (Expr V .bytes)) := combine xs.length xs

def truth (t : Target) (data : Expr V .bytes) (terms : Nat := 1) : Code V ι (Expr V .bool) := do
  let w ← readWord t data terms
  require w ≤ 1 else malformed t
  return w == 1

end Internal

namespace BN254

abbrev Base := Point U256
structure Extension where
  real : U256
  imaginary : U256
  deriving Value

abbrev Twist := Point Extension

abbrev G1 (V : Ty → Type) := Point (Expr V .u256)

structure Fp2 (V : Ty → Type) where
  real : Expr V .u256
  imaginary : Expr V .u256

abbrev G2 (V : Ty → Type) := Point (Fp2 V)

def encode (p : G1 V) := p.x.packBE ++ p.y.packBE

def encodePair (pair : G1 V × G2 V) :=
  let q := pair.2
  encode pair.1 ++ ((q.x.imaginary.packBE ++ q.x.real.packBE) ++
                    (q.y.imaginary.packBE ++ q.y.real.packBE))

def readPoint (t : Target) (data : Expr V .bytes) : Code V ι (G1 V) := do
  let out ← exactBytes t data 64
  return ⟨out.chunk 0, out.chunk 1⟩

def add (p q : G1 V) := readPoint (ι := ι) .bn254Add (encode p ++ encode q)
def mul (p : G1 V) (scalar : Expr V .u256) :=
  readPoint (ι := ι) .bn254Mul (encode p ++ scalar.packBE)

/-- EIP-197 defines the empty product as true. -/
def pairing (pairs : List (G1 V × G2 V)) :=
  truth (ι := ι) .bn254Pairing (join (pairs.map encodePair)) pairs.length

end BN254

namespace BLS12381

structure Field where
  high : U128
  low : U256
  deriving Value

structure Extension where
  c0 : Field
  c1 : Field
  deriving Value

abbrev Base := Point Field
abbrev Twist := Point Extension

/-- EIP-2537 pads the high limb of each coordinate to a full word.
These fixed-width structures therefore have their ABI encoding on the wire. -/
abbrev Fp (V : Ty → Type) := Field.Expr V
abbrev Fp2 (V : Ty → Type) := Extension.Expr V
abbrev G1 (V : Ty → Type) := Point.Expr Field V
abbrev G2 (V : Ty → Type) := Point.Expr Extension V

/-- Flatten the list into one ABI argument sequence. Pairing and MSM
consume the pairs back to back, without an array length or offsets. -/
def pairArgs {α β : Ty} : (xs : List (Expr V α × Expr V β)) →
    Args V (List.replicate xs.length [α, β]).flatten
  | [] => ()
  | (a, b) :: xs => (a, b, pairArgs xs)

def encodePairs {α β : Ty} (xs : List (Expr V α × Expr V β)) : Expr V .bytes :=
  abiEncode (ts := (List.replicate xs.length [α, β]).flatten) (pairArgs xs)

def readFp (t : Target) (out : Expr V .bytes) (i : Fin 7) : Code V ι (Fp V) := do
  let hi ← out.chunk (.const (BitVec.ofNat 256 i.val))
  require hi < 0x100000000000000000000000000000000 else malformed t
  return Field.Expr.mk hi.resize (out.chunk (.const (BitVec.ofNat 256 (i.val + 1))))

def readPoint1 (t : Target) (data : Expr V .bytes) (terms : Nat := 1) : Code V ι (G1 V) := do
  let out ← exactBytes t data 128 terms
  return Point.Expr.mk (← readFp t out 0) (← readFp t out 2)

def readPoint2 (t : Target) (data : Expr V .bytes) (terms : Nat := 1) : Code V ι (G2 V) := do
  let out ← exactBytes t data 256 terms
  return Point.Expr.mk (Extension.Expr.mk (← readFp t out 0) (← readFp t out 2))
    (Extension.Expr.mk (← readFp t out 4) (← readFp t out 6))

def mapFp (a : Fp V) := readPoint1 (ι := ι) .mapFp (ABI.encode a)
def mapFp2 (a : Fp2 V) := readPoint2 (ι := ι) .mapFp2 (ABI.encode a)
def g1Add (p q : G1 V) := readPoint1 (ι := ι) .g1Add (encodePairs [(p, q)])
def g2Add (p q : G2 V) := readPoint2 (ι := ι) .g2Add (encodePairs [(p, q)])

/-- EIP-2537 rejects empty multi-scalar multiplications and pairings. -/
def g1Msm (xs : List (G1 V × Expr V .u256)) (_ : xs ≠ [] := by simp) :=
  readPoint1 (ι := ι) .g1Msm (encodePairs xs) xs.length

def g2Msm (xs : List (G2 V × Expr V .u256)) (_ : xs ≠ [] := by simp) :=
  readPoint2 (ι := ι) .g2Msm (encodePairs xs) xs.length

def pairing (xs : List (G1 V × G2 V)) (_ : xs ≠ [] := by simp) :=
  truth (ι := ι) .blsPairing (encodePairs xs) xs.length

end BLS12381
end Omegyu.Std.Precompile
