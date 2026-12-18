import Omegyu.Crypto.Blake2
import Omegyu.Crypto.Curves
import Omegyu.Crypto.Digest
import Omegyu.Crypto.Keccak
import Omegyu.Crypto.ModExp
import Omegyu.Data.BN254
import Omegyu.Evm.Prague.Precompile
import Omegyu.Evm.Prague.Precompile.Bls

/-!
# Computing Prague precompile replies

Only the funded branch of the tariff requests a computation. The curve
primitives receive no EVM state, gas, address or complete precompile request.
-/

namespace Omegyu.Evm.Prague.Precompile

open Gas Gas.Precompile Crypto
open Omegyu.Std.Precompile (Target)

/-- Public-key recovery is also used for signed transaction admission.
Callers validate the signature scalars and parity for their own protocol. -/
def recoverAddress (ops : Curves) (hash : ByteArray) (parity : UInt8) (r s : U256) :
    Crypto.Checked Address := do
  let some key ← requireAnswer (ops.recover hash parity r.toBytes s.toBytes) | throw .invalid
  unless key.size == 64 do throw .unavailable
  return Address.ofWord (U256.ofBytes (Keccak.hash key))

private def recover (ops : Curves) (input : ByteArray) : Crypto.Checked ByteArray := do
  let data := ByteArray.slicePadded input 0 128
  let a ← recoverAddress ops (data.extract 0 32) (data[63]! - 27)
    (U256.ofBytes (data.extract 64 96)) (U256.ofBytes (data.extract 96 128))
  return a.toWord.toBytes

namespace BN254

/-- EIP-197 encodes each coordinate as an unreduced big-endian field
element, with the imaginary component first in the extension field. -/
def decode (ops : Curves) (g : Group) (input : ByteArray) (offset : Nat) :
    Crypto.Checked (ops.Point .bn254 g) := do
  let width := Curve.bn254.width g
  let data := ByteArray.slicePadded input offset width
  for i in [:width:32] do
    unless read data i 32 < Omegyu.BN254.prime do throw .invalid
  ops.point .bn254 g data

def add (ops : Curves) (input : ByteArray) : Crypto.Checked ByteArray := do
  let a ← decode ops .g1 input 0
  return (← a.plus (← decode ops .g1 input 64)).bytes

def mul (ops : Curves) (input : ByteArray) : Crypto.Checked ByteArray := do
  let a ← decode ops .g1 input 0
  return (← a.scale (U256.ofBytes (ByteArray.slicePadded input 64 32))).bytes

def check (ops : Curves) (input : ByteArray) : Crypto.Checked ByteArray := do
  unless input.size % 192 == 0 do throw .invalid
  let mut pairs := #[]
  for start in [:input.size:192] do
    pairs := pairs.push (← decode ops .g1 input start, ← decode ops .g2 input (start + 64))
  return U256.toBytes (if ← Curves.pairing pairs then 1 else 0)

end BN254

namespace Kzg

private def g1 : ByteArray :=
  (U256.toBytes 0x97f1d3a73197d7942695638c4fa9ac0f).extract 16 32 ++
  U256.toBytes 0xc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb

private def g2 : ByteArray :=
  U256.toBytes 0x93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049 ++
  U256.toBytes 0x334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051 ++
  U256.toBytes 0xc6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8

/-- The second monomial G2 element in the Ethereum KZG setup, compressed.
See c-kzg-4844 v2.1.8, src/trusted_setup.txt, line 4100. The generators
and this point suffice to check a single opening. -/
def tau : ByteArray :=
  U256.toBytes 0xb5bfd7dd8cdeb128843bc287230af38926187075cbfbefa81009a2ce615ac53d ++
  U256.toBytes 0x2914e5870cb452d2afaaab24f3499f72185cbfee53492714734429b7b38608e2 ++
  U256.toBytes 0x3926c911cceceac9a36851477ba4c60b087041de621000edc98edada20c1def2

def modulus : U256 := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

private def setup (ops : Curves) (g : Group) (data : ByteArray) :
    Crypto.Checked (ops.Point .bls381 g) :=
  (ops.point .bls381 g data).mapError fun _ => .unavailable

/-- Only canonical compressed points, including the unique infinity. -/
private def compressed (ops : Curves) (data : ByteArray) : Crypto.Checked (ops.Point .bls381 .g1) := do
  unless data.size == 48 && data[0]! ≥ 0x80 do throw .invalid
  if data[0]! ≥ 0xc0 then
    unless data[0]! == 0xc0 && (data.extract 1 48).data.all (· == 0) do throw .invalid
  ops.point .bls381 .g1 data

/-- Check e(C + zP − yG₁, G₂) · e(−P, [τ]G₂) = 1. Moving z to
the first group keeps G₂ arithmetic out of the foreign interface. -/
def verify (ops : Curves) (commitment proof : ByteArray) (z y : U256) : Crypto.Checked Bool := do
  if z ≥ modulus || y ≥ modulus then throw .invalid
  let c ← compressed ops commitment
  let p ← compressed ops proof
  let gen ← setup ops .g1 g1
  let left ← (← c.plus (← p.scale z)).plus (← gen.scale (modulus - y))
  let neg ← p.scale (modulus - 1)
  Curves.pairing #[(left, ← setup ops .g2 g2), (neg, ← setup ops .g2 tau)]

def evaluate (ops : Curves) (input : ByteArray) : Crypto.Checked ByteArray := do
  unless input.size == 192 do throw .invalid
  let commitment := input.extract 96 144
  let versioned := (Digest.sha256 commitment).set! 0 1
  unless input.extract 0 32 == versioned do throw .invalid
  unless ← verify ops commitment (input.extract 144 192) (U256.ofBytes (input.extract 32 64))
      (U256.ofBytes (input.extract 64 96)) do throw .invalid
  return U256.toBytes 4096 ++ modulus.toBytes

end Kzg

private def compute (ops : Curves) (a : Address) (input : ByteArray) : Crypto.Checked ByteArray := do
  if a == Target.ecRecover.address then return ← recover ops input
  if a == Target.sha256.address then return Digest.sha256 input
  if a == Target.ripemd160.address then return (U256.ofBytes (Digest.ripemd160 input)).toBytes
  if a == Target.modExp.address then
    return ModExp.compute input 96 (read input 0 32) (read input 32 32) (read input 64 32)
  if a == Target.bn254Add.address then return ← BN254.add ops input
  if a == Target.bn254Mul.address then return ← BN254.mul ops input
  if a == Target.bn254Pairing.address then return ← BN254.check ops input
  if a == Target.blake2f.address then return ← requireAnswer (Blake2.compress input)
  if a == Target.pointEvaluation.address then return ← Kzg.evaluate ops input
  if a == Target.g1Add.address then return ← Bls.add ops.bls .g1 input
  if a == Target.g1Msm.address then return ← Bls.msm ops.bls .g1 input
  if a == Target.g2Add.address then return ← Bls.add ops.bls .g2 input
  if a == Target.g2Msm.address then return ← Bls.msm ops.bls .g2 input
  if a == Target.blsPairing.address then return ← Bls.pairing ops.bls input
  if a == Target.mapFp.address then return ← Bls.map ops.bls .g1 input
  if a == Target.mapFp2.address then return ← Bls.map ops.bls .g2 input
  -- Identity and all other known responses are answered by the tariff.
  throw .unavailable

def host (ops : Curves) : Host := fun a bs =>
  match compute ops a bs with
  | .ok out => some (.output out)
  | .error .invalid => some .invalid
  | .error .unavailable => none

def oracle (ops : Curves) : Oracle .prague := table.oracle (host ops)

end Omegyu.Evm.Prague.Precompile
