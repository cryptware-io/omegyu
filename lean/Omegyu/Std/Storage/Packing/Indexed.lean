import Omegyu.Std.Storage.Packing.Lane
import Omegyu.Std.Storage.Packing.Convert

/-!
# Whole sequences with checked elements

A sequence stores its logical length even when several elements share
one data word. The writer starts each word at zero and commits it once,
when the last member of the word or the last element arrives.
-/

namespace Omegyu.Std.Packing

variable {V : Ty → Type} {ι : Operand} {t : Ty}

namespace Lane

variable (l : Lane t)

/-- Complete words need no prior load. A partial final word also gets
written, with zeroes in all unused positions. -/
def pushWord (xs : Ref V (.list (.value .u256))) (count i word : Expr V .u256)
    (item : Expr V t) : Code V ι (Expr V .u256) := do
  let x ← val item
  requireElse (l.format.check.predicate x) (panicWith 0x11)
  let next ← val (.bin .add i (.const 1))
  let pos ← val (l.index i)
  let w ← val (l.replace i word x)
  branch (.or (.bin .eq next count) (.bin .lt pos (l.index next)))
    (do (xs.item pos).set w
        return .const 0)
    (pure w)

end Lane

/-- Checked sequences and unrestricted collections use the same
word-local layout. Larger values own a complete storage image. -/
inductive Indexed (t : Ty) where
  | shared (lane : Lane t)
  | whole (image : Access t)

/-- Number of independent elements sharing one data word. -/
def Indexed.perWord : Indexed t → Nat
  | .shared l => l.perWord
  | .whole _ => 1

namespace Indexed

abbrev storage : Indexed t → Shape
  | .shared _ => .value .u256
  | .whole r => r.storage

def info : (f : Indexed t) → StorageInfo (.list f.storage)
  | .shared l => .packedList t l.width
  | .whole r => .list r.info

def decode : (f : Indexed t) → List f.storage.denote → List t.denote
  | .shared l => l.decode
  | .whole r => List.map r.decode

/-- The complete storage image addressed by a logical index. -/
def block : (f : Indexed t) → Ref V (.list f.storage) →
    Expr V .u256 → Ref V f.storage
  | .shared l, xs, i => xs.item (l.index i)
  | .whole _, xs, i => xs.item i

def read : (f : Indexed t) → Ref V (.list f.storage) →
    Expr V .u256 → Code V ι (Expr V t)
  | .shared l, xs, i => do val (l.extract i (← ((shared l).block xs i).load))
  | .whole r, xs, i => r.read ((whole r).block xs i)

/-- Only the shared case needs a live accumulator. -/
abbrev buffer : Indexed t → Ty
  | .shared _ => .u256
  | .whole _ => .unit

def step : (f : Indexed t) → Ref V (.list f.storage) → Expr V .u256 →
    Expr V .u256 → Expr V f.buffer → Expr V t → Code V ι (Expr V f.buffer)
  | .shared l, xs, count, i, word, x => l.pushWord xs count i word x
  | .whole r, xs, _, i, _, x => do
    r.write ((whole r).block xs i) x
    return .const ()

def install (f : Indexed t) (xs : Ref V (.list f.storage)) (count : Expr V .u256)
    (get : Expr V .u256 → Code V ι (Expr V t)) : Code V ι Unit := do
  xs.count.set count
  let _ ← forRange count (Expr.const (τ := f.buffer) f.buffer.zero) fun i word => do
    f.step xs count i word (← get i)
  pure ()

def Fits : Indexed t → t.denote → Prop
  | .shared l, x => l.format.Fits x
  | .whole r, x => r.Fits x

def Sized : Indexed t → t.denote → Prop
  | .shared _, _ => True
  | .whole r, x => r.Sized x

/-- The same list can occur as a value in another element. Each layer
publishes its own logical length at its own storage head. -/
def array (f : Indexed t) : Access (.array t) where
  storage := .list f.storage
  info := f.info
  decode := f.decode
  read xs := do
    let n ← xs.count.load
    forRange n (.const []) fun i acc => do
      return .bin .snoc acc (← f.read xs i)
  write xs e := do
    let items ← val e
    f.install xs (.un .count items) fun i => val (.bin .item items i)
  Fits xs := ∀ x ∈ xs, f.Fits x
  Sized xs := xs.length < 2 ^ 256 ∧ ∀ x ∈ xs, f.Sized x

end Indexed
end Omegyu.Std.Packing
