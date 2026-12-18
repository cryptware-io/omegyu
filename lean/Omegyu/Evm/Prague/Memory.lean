import Omegyu.Evm.Prague.Price

/-!
# Prague active memory

Reachable intervals are specified by stack positions. Only the two
arguments of a nonempty interval determine its exclusive upper end.
A static refusal, an invalid return-data copy or oversized init code
does not allocate memory in the failing frame.
-/

namespace Omegyu.Evm.Prague

def interval (offset size : U256) : Nat × Nat :=
  if size = 0 then (0, 0) else (offset.toNat, size.toNat)

def ranges (b : Nat) (x : Nat → U256) (readOnly : Bool) (reply : Nat) : List (Nat × Nat) :=
  match b with
  | 0x20 | 0xf3 | 0xfd => [interval (x 0) (x 1)]
  | 0x37 | 0x39 => [interval (x 0) (x 2)]
  | 0x3c => [interval (x 1) (x 3)]
  | 0x3e => if (x 1).toNat + (x 2).toNat ≤ reply then [interval (x 0) (x 2)] else []
  | 0x51 | 0x52 => [((x 0).toNat, 32)]
  | 0x53 => [((x 0).toNat, 1)]
  | 0x5e => [interval (x 1) (x 2), interval (x 0) (x 2)]
  | 0xa0 => if readOnly then [] else [interval (x 0) (x 1)]
  | 0xf0 | 0xf5 =>
    if readOnly = true ∨ (x 2).toNat > 49152 then [] else [interval (x 1) (x 2)]
  | 0xf1 | 0xf2 =>
    if b = 0xf1 ∧ readOnly = true ∧ x 2 ≠ 0 then []
    else [interval (x 3) (x 4), interval (x 5) (x 6)]
  | 0xf4 | 0xfa => [interval (x 2) (x 3), interval (x 4) (x 5)]
  | _ => []

def endOf (r : Nat × Nat) : Nat := if r.2 = 0 then 0 else r.1 + r.2

def high (before : Nat) (rs : List (Nat × Nat)) : Nat := (rs.map endOf).foldr max before

def cost (bytes : Nat) : Nat :=
  let n := (bytes + 31) / 32
  3 * n + n ^ 2 / 512

end Omegyu.Evm.Prague
