/-!
# Prague instruction format

The numeric tables are independent of the interpreter, assembly
optimizer and gas evaluator. They specify the accepted byte ranges,
length, minimum stack and resulting height, and fixed or minimum
gas before memory and data-dependent work.
-/

namespace Omegyu.Evm.Prague

def legal (b : Nat) : Bool :=
  b ≤ 0x0b || (0x10 ≤ b && b ≤ 0x1d) || b == 0x20 ||
  (0x30 ≤ b && b ≤ 0x4a) || (0x50 ≤ b && b ≤ 0xa4) ||
  (0xf0 ≤ b && b ≤ 0xf5) || b == 0xfa || b == 0xfd || b == 0xff

/-- All undefined encodings cause the invalid-instruction exception. -/
def canonical (b : Nat) : Nat := if legal b then b else 0xfe

def width (b : Nat) : Nat := if 0x60 ≤ b ∧ b ≤ 0x7f then b - 0x5e else 1

/-- Minimum input height and height after execution at that minimum.
DUP and SWAP inspect values without removing them. -/
def stack (b : Nat) : Nat × Nat :=
  if 0x5f ≤ b ∧ b ≤ 0x7f then (0, 1)
  else if 0x80 ≤ b ∧ b ≤ 0x8f then (b - 0x7f, b - 0x7e)
  else if 0x90 ≤ b ∧ b ≤ 0x9f then (b - 0x8e, b - 0x8e)
  else if 0xa0 ≤ b ∧ b ≤ 0xa4 then (b - 0x9e, 0)
  else match b with
    | 0x01 | 0x02 | 0x03 | 0x04 | 0x05 | 0x06 | 0x07 | 0x0a | 0x0b
    | 0x10 | 0x11 | 0x12 | 0x13 | 0x14 | 0x16 | 0x17 | 0x18 | 0x1a
    | 0x1b | 0x1c | 0x1d | 0x20 => (2, 1)
    | 0x08 | 0x09 | 0xf0 => (3, 1)
    | 0x15 | 0x19 | 0x31 | 0x35 | 0x3b | 0x3f | 0x40 | 0x49 | 0x51
    | 0x54 | 0x5c => (1, 1)
    | 0x30 | 0x32 | 0x33 | 0x34 | 0x36 | 0x38 | 0x3a | 0x3d | 0x41
    | 0x42 | 0x43 | 0x44 | 0x45 | 0x46 | 0x47 | 0x48 | 0x4a | 0x58
    | 0x59 | 0x5a => (0, 1)
    | 0x37 | 0x39 | 0x3e | 0x5e => (3, 0)
    | 0x3c => (4, 0)
    | 0x50 | 0x56 | 0xff => (1, 0)
    | 0x52 | 0x53 | 0x55 | 0x57 | 0x5d | 0xf3 | 0xfd => (2, 0)
    | 0xf1 | 0xf2 => (7, 1)
    | 0xf4 | 0xfa => (6, 1)
    | 0xf5 => (4, 1)
    | _ => (0, 0)

/-- Rows start at byte 0, 16, 32 and so on. The repeated runs cover
PUSH1 through SWAP16 and the unassigned region after LOG4. -/
def prices : List Nat :=
  [0,3,5,3,5,5,5,5,8,8,10,5,0,0,0,0,
   3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,0,
   30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   2,100,2,2,2,3,2,3,2,3,2,100,100,2,3,100,
   20,2,2,2,2,2,2,5,2,3,2,0,0,0,0,0,
   2,3,3,3,100,100,8,10,2,2,2,1,100,100,3,2] ++
  List.replicate 64 3 ++ [375,750,1125,1500,1875] ++ List.replicate 75 0 ++
  [32000,100,100,0,100,32000,0,0,0,0,100,0,0,0,0,5000]

def minimum (b : Nat) : Nat := prices[b]?.getD 0

end Omegyu.Evm.Prague
