import Omegyu.Crypto.Curves

/-!
# EIP-2537 wire format

Each field element occupies 64 big-endian bytes. The arithmetic interface
uses 48 bytes per coordinate, in the same order as the wire (c₀ then c₁).
All-zero affine coordinates denote infinity.
-/

namespace Omegyu.Evm.Prague.Precompile.Bls

open Crypto

def prime : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

def width : Group → Nat
  | .g1 => 128
  | .g2 => 256

/-- Check all 512 bits before discarding the 16 padding bytes. -/
def fields (input : ByteArray) (start size : Nat) : Checked ByteArray := do
  unless start + size ≤ input.size do throw .invalid
  let mut raw := ByteArray.empty
  for i in [start:start+size:64] do
    let hi := U256.ofBytes (input.extract i (i + 32))
    let lo := U256.ofBytes (input.extract (i + 32) (i + 64))
    unless hi.toNat * 2^256 + lo.toNat < prime do throw .invalid
    raw := raw ++ input.extract (i + 16) (i + 64)
  return raw

structure Point (ops : Bls) (g : Group) (subgroup : Bool) where
  raw : ByteArray
  size : raw.size = width g / 64 * 48
  valid : ops.member g subgroup raw = some true

def point (ops : Bls) (g : Group) (subgroup : Bool) (raw : ByteArray) :
    Checked (Point ops g subgroup) :=
  if h : raw.size = width g / 64 * 48 then
    match ok : ops.member g subgroup raw with
    | some true => .ok ⟨raw, h, ok⟩
    | some false => .error .invalid
    | none => .error .unavailable
  else .error .invalid

private def decode (ops : Bls) (g : Group) (subgroup : Bool) (input : ByteArray) (i : Nat) :
    Checked (Point ops g subgroup) := do
  point ops g subgroup (← fields input i (width g))

private def encode (ops : Bls) (g : Group) (subgroup : Bool) (answer : Option ByteArray) :
    Checked ByteArray := do
  let raw ← requireAnswer answer
  let .ok p := point ops g subgroup raw | throw .unavailable
  let pad : ByteArray := ⟨Array.replicate 16 0⟩
  let mut out := ByteArray.empty
  for i in [:p.raw.size:48] do
    out := out ++ pad ++ p.raw.extract i (i + 48)
  return out

def add (ops : Bls) (g : Group) (input : ByteArray) : Checked ByteArray := do
  unless input.size == 2 * width g do throw .invalid
  let p ← decode ops g false input 0
  let q ← decode ops g false input (width g)
  encode ops g false (ops.add g p.raw q.raw)

def msm (ops : Bls) (g : Group) (input : ByteArray) : Checked ByteArray := do
  let stride := width g + 32
  unless input.size > 0 && input.size % stride == 0 do throw .invalid
  let mut ps := ByteArray.empty
  let mut ks := ByteArray.empty
  for j in [:input.size / stride] do
    let i := j * stride
    let p ← decode ops g true input i
    ps := ps ++ p.raw
    -- Scalars may use the entire 256-bit range.
    ks := ks ++ input.extract (i + width g) (i + stride)
  encode ops g true (ops.msm g ps ks)

def pairing (ops : Bls) (input : ByteArray) : Checked ByteArray := do
  unless input.size > 0 && input.size % 384 == 0 do throw .invalid
  let mut ps := ByteArray.empty
  let mut qs := ByteArray.empty
  for i in [:input.size:384] do
    ps := ps ++ (← decode ops .g1 true input i).raw
    qs := qs ++ (← decode ops .g2 true input (i + 128)).raw
  return U256.toBytes (if ← requireAnswer (ops.pair ps qs) then 1 else 0)

def map (ops : Bls) (g : Group) (input : ByteArray) : Checked ByteArray := do
  unless input.size == width g / 2 do throw .invalid
  encode ops g true (ops.map g (← fields input 0 input.size))

end Omegyu.Evm.Prague.Precompile.Bls
