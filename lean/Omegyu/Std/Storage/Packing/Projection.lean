import Omegyu.Std.Storage.Packing.Layout

/-!
# Projecting typed values out of shared storage

A group owns a finite block of words. A projection names a checked
interval within it. The format chooses the positions of the leaves
inside the interval, including any alignment gaps. Separate groups
can be loaded independently.
-/

namespace Omegyu.Std.Packing

structure Group where
  count : Nat
  parts : List Bits
  fits : ∀ b ∈ parts, b.offset + b.width ≤ count * 256 := by decide
  apart : parts.Pairwise Bits.Apart := by decide

def Group.block (g : Group) : Block g.count := Block.ofSize g.count

/-- A one-word group can also describe its byte offsets to Solidity. -/
def Group.word (g : Group) (one : g.count = 1) : Packing where
  fields := g.parts
  fits := by simpa [Bits.Fits, one] using g.fits
  apart := g.apart

/-- Only a format with no side data may live entirely in the block.
A total format needs no range check. -/
structure Part (g : Group) (τ : Ty) where
  format : Format τ
  index : Fin g.parts.length
  offset : Nat
  selected : g.parts.get index = ⟨offset, format.stop offset - offset⟩ := by rfl
  empty : Image.empty format.side = true := by rfl

/-- An unrestricted setter requires evidence for every input.
A checked writer can use the same projection after checking its value. -/
structure Part.Total (g : Group) (τ : Ty) extends Part g τ where
  total : ∀ x, format.Fits x

variable {τ : Ty} {V : Ty → Type} {g : Group}

namespace Part

variable (p : Part g τ)

def read (w : g.block.ty.denote) : τ.denote :=
  p.format.read p.offset (g.block.words w) p.format.side.zero

def put (w : g.block.ty.denote) (x : τ.denote) : g.block.ty.denote :=
  g.block.take (p.format.put p.offset x (g.block.words w))

def extract (w : Expr V g.block.ty) : Expr V τ :=
  p.format.extract p.offset (g.block.project w) (.const p.format.side.zero)

def replace (w : Expr V g.block.ty) (x : Expr V τ) : Expr V g.block.ty :=
  g.block.intro (p.format.replace p.offset x (g.block.project w))

end Part

end Omegyu.Std.Packing
