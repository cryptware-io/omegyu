/-!
# Recursive length prefix

RLP describes byte strings and lists. A schema can give a string an
additional meaning, for example the minimal unsigned integer convention.
Encoding may fail only when a payload needs more than eight length bytes.
-/

namespace Omegyu

inductive Rlp where
  | bytes (data : List UInt8)
  | list (items : List Rlp)
  deriving Inhabited, Repr, BEq

namespace Rlp

abbrev Bytes := List UInt8

def binary (data : ByteArray) : Rlp := .bytes data.data.toList

def asBytes? : Rlp → Option ByteArray
  | .bytes bs => some bs.toByteArray
  | .list _ => none

/-- Minimal, big-endian natural numbers. Zero has no digits. -/
def digits (n : Nat) : Bytes :=
  if _h : n = 0 then []
  else digits (n / 256) ++ [UInt8.ofNat n]
termination_by n
decreasing_by omega

def number (bs : Bytes) : Nat := bs.foldl (fun n b => 256 * n + b.toNat) 0

def uint (n : Nat) : Rlp := .bytes (digits n)

def asNat? : Rlp → Option Nat
  | .bytes bs => if digits (number bs) == bs then some (number bs) else none
  | .list _ => none

inductive Kind where
  | string
  | sequence
  deriving DecidableEq

def Kind.base : Kind → Nat
  | .string => 128
  | .sequence => 192

def single : Kind → Bytes → Bool
  | .string, [b] => b.toNat < 128
  | _, _ => false

/-- Frame a string or concatenated list body with its canonical header. -/
def frame (k : Kind) (body : Bytes) : Option Bytes :=
  if single k body then some body
  else if body.length ≤ 55 then some (UInt8.ofNat (k.base + body.length) :: body)
  else if body.length < 2 ^ 64 then
    let size := digits body.length
    some (UInt8.ofNat (k.base + 55 + size.length) :: (size ++ body))
  else none

mutual
  def encode : Rlp → Option Bytes
    | .bytes bs => frame .string bs
    | .list xs => (payload xs).bind (frame .sequence)

  def payload : List Rlp → Option Bytes
    | [] => some []
    | x :: xs => do return (← encode x) ++ (← payload xs)
end

/-- Determine the payload bounds. Canonicality is checked at the
outer boundary so there is one owner for all encoding rules. -/
def bounds (tag : UInt8) (tail : Bytes) : Kind × Nat × Bytes :=
  if tag.toNat < 128 then (.string, 1, tag :: tail)
  else
    let k := if tag.toNat < 192 then Kind.string else .sequence
    let offset := tag.toNat - k.base
    if offset ≤ 55 then (k, offset, tail)
    else
      let width := offset - 55
      (k, number (tail.take width), tail.drop width)

def scan : Nat → Bytes → Option (List Rlp)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, tag :: tail => do
    let (kind, size, contents) := bounds tag tail
    let body := contents.take size
    let item ← match kind with
      | .string => some (Rlp.bytes body)
      | .sequence => Rlp.list <$> scan fuel body
    return item :: (← scan fuel (contents.drop size))

/-- A successful parse carries evidence that the entire input is canonical.
The bound for the structurally recursive scan comes from the input itself. -/
def checked (input : Bytes) : Option {x : Rlp // encode x = some input} := do
  let some [x] := scan input.length input | none
  if ok : encode x = some input then some ⟨x, ok⟩ else none

def decode (input : Bytes) : Option Rlp := (checked input).map Subtype.val

end Rlp
end Omegyu
