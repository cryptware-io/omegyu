import Omegyu.Std.Crypto.Precompile.Curves

/-!
# Mixed-width precompiles

EIP-152 takes a four-byte big-endian count followed by little-endian
64-bit words and one flag byte. EIP-4844 takes three words and two
compressed 48-byte strings, without the BLS field padding.
-/

namespace Omegyu

variable {ι : Operand} {V : Ty → Type}

/-- Reverse eight bytes by exchanging adjacent bytes, halfwords and words. -/
def Expr.swap64 (x : Expr V .u64) : Expr V .u64 :=
  let y := (x &&& 0x00ff00ff00ff00ff) <<< 8 ||| ((x >>> 8) &&& 0x00ff00ff00ff00ff)
  let z := (y &&& 0x0000ffff0000ffff) <<< 16 ||| ((y >>> 16) &&& 0x0000ffff0000ffff)
  z <<< 32 ||| z >>> 32

namespace Std.Precompile

open Omegyu.Dsl Internal

structure Blake (V : Ty → Type) where
  rounds : Expr V .u32
  state : Vector (Expr V .u64) 8
  block : Vector (Expr V .u64) 16
  low : Expr V .u64
  high : Expr V .u64
  finalBlock : Expr V .bool

def Blake.encode (b : Blake V) : Expr V .bytes :=
  let lanes := b.state.toList ++ b.block.toList ++ [b.low, b.high]
  let flag : Expr V .u8 := .un .boolToUint b.finalBlock
  join (b.rounds.packBE :: (lanes.map fun x => x.swap64.packBE) ++ [flag.packBE])

def Blake.lane (out : Expr V .bytes) (i : Fin 8) : Expr V .u64 :=
  let w := out.chunk (.const (BitVec.ofNat 256 (i.val / 4)))
  let shift := 64 * (3 - i.val % 4)
  ((w >>> .const (BitVec.ofNat 256 shift)).resize : Expr V .u64).swap64

def blake2f (b : Blake V) : Code V ι (Vector (Expr V .u64) 8) := do
  let out ← exactBytes .blake2f b.encode 64
  return Vector.ofFn (Blake.lane out)

/-- The two limbs contain exactly 48 bytes, including compression flags. -/
structure Compressed (V : Ty → Type) where
  high : Expr V .u128
  low : Expr V .u256

def Compressed.encode (p : Compressed V) := p.high.packBE ++ p.low.packBE

structure Kzg (V : Ty → Type) where
  versionedHash : Expr V .bytes32
  z : Expr V .u256
  y : Expr V .u256
  commitment : Compressed V
  proof : Compressed V

def Kzg.encode (k : Kzg V) :=
  (k.versionedHash.asWord.packBE ++ (k.z.packBE ++ k.y.packBE)) ++
    (k.commitment.encode ++ k.proof.encode)

/-- Continue only when the native proof succeeds and both EIP-4844
constants match the expected chain parameters. -/
def pointEvaluation (k : Kzg V) : Code V ι Unit := do
  let out ← exactBytes .pointEvaluation k.encode 64
  require out.chunk 0 == 4096 &&
      out.chunk 1 == 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001 else
    malformed .pointEvaluation

end Std.Precompile
end Omegyu
