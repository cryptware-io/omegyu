import Omegyu.Std.Storage.Packing.Projection
import Omegyu.Std.Storage.Packing.Total

/-!
# Fixed-width elements at computed indices

An element occupies a contiguous part of one word. A word holds as many
whole elements as fit. The remaining high bits stay untouched. Only the
element codec knows about the logical type, including nested alternatives.
-/

namespace Omegyu.Std.Packing

/-- A word-local format, with optional padding up to the chosen stride. -/
structure Lane (t : Ty) where
  format : Format t
  width : Nat
  positive : 0 < width
  fits : width ≤ 256
  room : format.stop 0 ≤ width
  empty : Image.empty format.side = true

structure Lane.Total (t : Ty) extends Lane t where
  total : ∀ x, format.Fits x

namespace Lane

variable {t : Ty} {V : Ty → Type} (l : Lane t)

/-- Share a word exactly when the entire element is inline and at
least two positive-width elements fit. -/
abbrev Shareable (f : Format t) : Prop :=
  0 < f.stop 0 ∧ f.stop 0 ≤ 128 ∧ Image.empty f.side = true

def of (f : Format t) (h : Shareable f) : Lane t :=
  ⟨f, f.stop 0, h.1, Nat.le_trans h.2.1 (by decide), Nat.le_refl _, h.2.2⟩

def perWord : Nat := 256 / l.width

def offset (i : Nat) : Nat := i % l.perWord * l.width

def bound : Fin 257 := ⟨l.width, Nat.lt_succ_of_le l.fits⟩

def group : Group where
  count := 1
  parts := [⟨0, l.format.stop 0⟩]
  fits := by simp [Nat.le_trans l.room l.fits]
  apart := by simp

def part : Part l.group t where
  format := l.format
  index := ⟨0, by exact Nat.zero_lt_succ _⟩
  offset := 0
  empty := l.empty

/-- Read the element in the supplied word. Its neighbors are outside
the interval on which the format can depend. -/
def read (i : Nat) (w : U256) : t.denote :=
  l.part.read (w >>> l.offset i)

def mask : U256 := (BitVec.allOnes l.width).setWidth 256

def encode (x : t.denote) : U256 := l.part.put (0 : U256) x

def put (i : Nat) (w : U256) (x : t.denote) : U256 :=
  (w &&& ~~~(l.mask <<< l.offset i)) ||| (l.encode x <<< l.offset i)

/-- Both divisors are positive. The offset product is below 256. -/
def index (i : Expr V .u256) : Expr V .u256 :=
  .bin .div i (.const (BitVec.ofNat 256 l.perWord))

def shift (i : Expr V .u256) : Expr V .u256 :=
  .bin .wrapMul (.bin .mod i (.const (BitVec.ofNat 256 l.perWord)))
    (.const (BitVec.ofNat 256 l.width))

def extract (i w : Expr V .u256) : Expr V t :=
  l.part.extract (.bin .shr w (l.shift i))

def replace (i w : Expr V .u256) (x : Expr V t) : Expr V .u256 :=
  let pos := l.shift i
  let clear := Expr.un (.complement (.uint 256)) (.bin .shl (.const l.mask) pos)
  .bin .bitOr (.bin .bitAnd w clear) (.bin .shl (l.part.replace (.const (0 : U256)) x) pos)

/-- The raw count is the element count. Only the prefix of words up
to the last bucket contains data. Convert once for indexed reads. -/
def decode (l : Lane t) (ws : List U256) : List t.denote :=
  let words := ws.toArray
  (List.range ws.length).map fun i => l.read i (words[i / l.perWord]?.getD 0)

end Lane
end Omegyu.Std.Packing
