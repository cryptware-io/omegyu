import Omegyu.Dsl.Deriving
import Omegyu.Dsl.Notation

/-!
# Indexed flags

A word holds 256 flags, least significant first. Use `test` and `put` on
a local word, or `get`, `set` and `clear` on a stored bitmap. Storage
allocates only the buckets written, in the enclosing region.
-/

namespace Omegyu.Std

open Dsl

structure Bitmap where
  words : U256 → U256
  deriving Storable

namespace Bitmap

variable {ι : Operand} {V : Ty → Type}

def bucket (i : Expr V .u256) : Expr V .u256 := .bin .shr i 8

def offset (i : Expr V .u256) : Expr V .u256 := .bin .bitAnd i 255

/-- Read a flag within a word. The low eight bits select the position. -/
def test (word i : Expr V .u256) : Expr V .bool :=
  Expr.eq (.bin .bitAnd (.bin .shr word (offset i)) 1) (1 : Expr V .u256)

/-- Setting and clearing each compile to one shift and a mask operation.
The choice is made while building the expression. -/
def put (word i : Expr V .u256) (bit : Bool) : Expr V .u256 :=
  let mask : Expr V .u256 := .bin .shl 1 (offset i)
  if bit then .bin .bitOr word mask
  else .bin .bitAnd word (.un (.complement (.uint 256)) mask)

def At.get (s : At V) (i : Expr V .u256) : Code V ι (Expr V .bool) := do
  test (← s.words[bucket i].load) i

def At.write (s : At V) (i : Expr V .u256) (bit : Bool) : Code V ι Unit := do
  let cell := s.words[bucket i]
  cell.set (put (← cell.load) i bit)

def At.set (s : At V) (i : Expr V .u256) : Code V ι Unit := s.write i true

def At.clear (s : At V) (i : Expr V .u256) : Code V ι Unit := s.write i false

end Bitmap
end Omegyu.Std
