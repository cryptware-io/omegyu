import Omegyu.Std.Storage.Packing.Request.Law

/-!
# Placing ordered fields around reserved intervals

An automatic field can start later than its predecessor ends. Its first
scalar must fit at that address. It owns one contiguous interval, including
any padding before later scalars. A field with an independent base starts
at a word boundary. All addresses are relative to the enclosing record.
-/

namespace Omegyu.Std.Packing.Reservation

/-- Space for one field. The capacity test can describe legal layouts
without selecting the positions of their leaves. -/
structure Space where
  first : Fin 257
  stop : Nat → Nat
  Fits : Nat → Nat → Prop
  tight : ∀ p e, Fits p e ↔ stop p ≤ e
  advance : ∀ p, p ≤ stop p
  monotone : ∀ {p q}, p ≤ q → stop p ≤ stop q

def Space.value (t : Ty) : Space :=
  let f := layout t
  ⟨firstWidth t, f.stop, (Request.ofType t).Fits, layout_tight t, f.advance,
    fun h => (layout_tight t).monotone h⟩

def Space.independent (n : Nat) : Space :=
  ⟨256, fun p => p + n * 256, fun p e => p + n * 256 ≤ e,
    fun _ _ => Iff.rfl, fun _ => Nat.le_add_right _ _, fun h => Nat.add_le_add_right h _⟩

instance : Inhabited Space := ⟨.independent 0⟩

/-- Half-open bit interval relative to the parent. -/
structure Interval where
  start : Nat
  stop : Nat
  deriving Inhabited, Repr, DecidableEq

def Space.place (s : Space) (p : Nat) : Interval :=
  let start := Range.start p s.first
  ⟨start, s.stop start⟩

/-- A reservation before the cursor never moves the cursor backwards. -/
def Space.available (s : Space) (p : Nat) : List Interval → Interval
  | [] => s.place p
  | x :: xs =>
    let a := s.place p
    if a.stop ≤ x.start then a else s.available (max p x.stop) xs

variable {α : Type}

/-- Retain the original fields so the caller can build the projections
without matching names or recomputing the placement. -/
def assign (space : α → Space) (reserved : List Interval) (p : Nat) :
    List α → List (α × Interval)
  | [] => []
  | f :: fs =>
    let a := (space f).available p reserved
    (f, a) :: assign space reserved a.stop fs

def ordered (reserved : List Interval) : List Interval :=
  reserved.mergeSort fun a b => a.start ≤ b.start

def plan (space : α → Space) (reserved : List Interval) (fs : List α) :
    List (α × Interval) :=
  assign space (ordered reserved) 0 fs

end Omegyu.Std.Packing.Reservation
