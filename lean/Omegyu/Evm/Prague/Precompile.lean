import Omegyu.Evm.Gas.Precompile
import Omegyu.Data.Precompile
import Omegyu.Evm.Prague.Precompile.Prices

/-!
# Prague native contracts

EIP-2565 prices MODEXP from three declared lengths and at most 32
exponent bytes. EIP-152 reads its round count in big-endian order.
Curve and proof verification are supplied by the native host.
-/

namespace Omegyu.Evm.Prague.Precompile

open Gas Gas.Precompile
open Omegyu.Std.Precompile (Target)

def read (input : ByteArray) (start len : Nat) : Nat :=
  (U256.ofBytes (ByteArray.slicePadded input start len)).toNat

def modExpCost (base exponent modulus head : Nat) : Nat :=
  let limbs := (max base modulus + 7) / 8
  let iterations := max 1 (8 * (exponent - 32) + head.log2)
  max 200 (limbs * limbs * iterations / 3)

def modExp (input : ByteArray) : Quote :=
  let base := read input 0 32
  let exponent := read input 32 32
  let modulus := read input 64 32
  let head := read input (96 + base) (min 32 exponent)
  .charge (modExpCost base exponent modulus head)
    (if modulus = 0 then .known .empty else .total modulus)

def ecRecover (input : ByteArray) : Quote :=
  let v := read input 32 32
  let r := read input 64 32
  let s := read input 96 32
  let order := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
  .charge 3000 (if (v = 27 ∨ v = 28) ∧ 0 < r ∧ r < order ∧ 0 < s ∧ s < order then
    .optional 32 else .known .empty)

def pairing (input : ByteArray) : Quote :=
  if input.size % 192 = 0 then
    .charge (bn254PairingCost (input.size / 192))
      (if input.size = 0 then .known (U256.toBytes 1) else .checked 32)
  else .malformed

def blake2f (input : ByteArray) : Quote :=
  if input.size = 213 ∧ read input 212 1 ≤ 1 then
    .charge (read input 0 4) (.total 64)
  else .malformed

def pointEvaluation (input : ByteArray) : Quote :=
  if input.size = 192 then .charge pointEvaluationCost (.checked 64) else .malformed

def fixed (size width fee : Nat) (input : ByteArray) : Quote :=
  if input.size = size then .charge fee (.checked width) else .malformed

def batch (stride width : Nat) (price : Nat → Nat) (input : ByteArray) : Quote :=
  if input.size ≥ stride ∧ input.size % stride = 0 then
    .charge (price (input.size / stride)) (.checked width)
  else .malformed

def entries : List (Address × Tariff) := [
  (Target.ecRecover.address, ecRecover),
  (Target.sha256.address, fun bs => .charge (60 + 12 * words bs.size) (.total 32)),
  (Target.ripemd160.address, fun bs => .charge (600 + 120 * words bs.size) (.total 32)),
  (Target.identity.address, fun bs => .charge (15 + 3 * words bs.size) (.known bs)),
  (Target.modExp.address, modExp),
  (Target.bn254Add.address, fun _ => .charge bn254AddCost (.checked 64)),
  (Target.bn254Mul.address, fun _ => .charge bn254MulCost (.checked 64)),
  (Target.bn254Pairing.address, pairing),
  (Target.blake2f.address, blake2f),
  (Target.pointEvaluation.address, pointEvaluation),
  (Target.g1Add.address, fixed 256 128 g1AddCost),
  (Target.g1Msm.address, batch 160 128 (msmCost .g1)),
  (Target.g2Add.address, fixed 512 256 g2AddCost),
  (Target.g2Msm.address, batch 288 256 (msmCost .g2)),
  (Target.blsPairing.address, batch 384 32 blsPairingCost),
  (Target.mapFp.address, fixed 64 128 mapFpCost),
  (Target.mapFp2.address, fixed 128 256 mapFp2Cost) ]

def table : Table .prague where
  entries := entries
  unique := by decide
  complete := List.Perm.refl _

end Omegyu.Evm.Prague.Precompile
