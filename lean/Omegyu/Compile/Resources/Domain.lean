import Omegyu.Compile.Resources.Measure

/-!
# A finite partition of the measured words of calldata

An ABI walk may locate the next word using all earlier lengths. Each
branch covers a closed interval and records the offset it measured.
Pointers are checked against the canonical position for that branch.
-/

namespace Omegyu.Resources

open Evm.Gas

/-- An inclusive interval. Counts from repeated elements add together. -/
structure Span where
  lo : Nat
  hi : Nat
  deriving Repr

instance (n : Nat) : OfNat Span n := ⟨⟨0, n⟩⟩
instance : Coe Nat Span := ⟨fun n => ⟨0, n⟩⟩

def Span.exact (n : Nat) : Span := ⟨n, n⟩
def Span.between (lo hi : Nat) : Span := ⟨lo, hi⟩

def Span.Contains (s : Span) (n : Nat) := s.lo ≤ n ∧ n ≤ s.hi

def Within : List Span → List Nat → Prop
  | [], [] => True
  | s :: ss, n :: ns => s.Contains n ∧ Within ss ns
  | _, _ => False

def Span.values (s : Span) := List.range' s.lo (s.hi + 1 - s.lo)

theorem Span.mem {s : Span} {n : Nat} (h : s.Contains n) : n ∈ s.values := by
  rw [values, List.mem_range'_1]
  unfold Contains at h
  omega

/-- A coordinate can have many occurrences inside an array. -/
structure Axis where
  coord : Nat
  offset : U256
  units : Units
  span : Span
  deriving Repr

def Axis.last (a : Axis) := a.units.index a.span.hi
def Axis.first (a : Axis) := min (a.units.index a.span.lo) a.last

def Axis.pick (a : Axis) (data : ByteArray) :=
  max a.first (min (a.units.index (Stack.load data a.offset).toNat) a.last)

def Axis.window (a : Axis) (i : Nat) : Stack.Window :=
  let clamp := fun n => min (min (max n a.span.lo) a.span.hi) (2^256 - 1)
  { offset := a.offset
    lo := BitVec.ofNat 256 (clamp (a.units.low i))
    hi := BitVec.ofNat 256 (clamp (a.units.high i))
    ordered := by
      have le : a.units.low i ≤ a.units.high i := by
        cases a.units <;> simp only [Units.low, Units.high] <;> omega
      have small (n : Nat) : clamp n < 2^256 := by unfold clamp; omega
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (small _), Nat.mod_eq_of_lt (small _)]
      unfold clamp
      omega }

structure Cell where
  pointers : List (U256 × U256) := []
  reads : List (Nat × Stack.Window) := []
  deriving Repr

namespace Cell

def guard (p : U256 × U256) (c : Cell) : Cell := { c with pointers := p :: c.pointers }

def add (a : Axis) (i : Nat) (c : Cell) : Cell :=
  { c with reads := (a.coord, a.window i) :: c.reads }

def route (c : Cell) (sig : Sig) : Route :=
  c.reads.foldr (fun x r => .within r x.2)
    (c.pointers.foldl (fun r p => r.wordEq p.1 p.2) (.method sig))

private def sum (coord : Nat) (f : Stack.Window → Nat) (ws : List (Nat × Stack.Window)) :=
  (ws.map fun x => if x.1 = coord then f x.2 else 0).sum

def box (c : Cell) (arity : Nat) : List Span :=
  (List.range arity).map fun i => ⟨sum i (·.lo.toNat) c.reads, sum i (·.hi.toNat) c.reads⟩

def values (c : Cell) (data : ByteArray) : List (Nat × Nat) :=
  c.reads.map fun (i, w) => (i, (Stack.load data w.offset).toNat)

def totals (arity : Nat) (xs : List (Nat × Nat)) : List Nat :=
  (List.range arity).map fun i => (xs.map fun x => if x.1 = i then x.2 else 0).sum

def point (c : Cell) (arity : Nat) (data : ByteArray) : List Nat :=
  totals arity (c.values data)

private theorem inside {data : ByteArray} (i : Nat) {base : Route} {ws : List (Nat × Stack.Window)}
    (h : (ws.foldr (fun x r => Route.within r x.2) base).Selects data) :
    sum i (·.lo.toNat) ws ≤ sum i (fun w => (Stack.load data w.offset).toNat) ws ∧
      sum i (fun w => (Stack.load data w.offset).toNat) ws ≤ sum i (·.hi.toNat) ws := by
  induction ws with
  | nil => simp [sum]
  | cons x xs ih =>
    rw [List.foldr_cons, Route.Selects] at h
    obtain ⟨lo, hi⟩ := ih h.1
    have limits := h.2
    simp only [Stack.Window.Accepts, BitVec.le_def] at limits
    simp only [sum, List.map_cons, List.sum_cons] at *
    split <;> omega

theorem contains {c : Cell} {sig : Sig} {data : ByteArray} (arity : Nat)
    (h : (c.route sig).Selects data) :
    Within (c.box arity) (c.point arity data) := by
  unfold box point totals values
  simp only [List.map_map, Function.comp_def]
  generalize List.range arity = indices
  induction indices with
  | nil => trivial
  | cons i _ ih => exact ⟨inside i h, ih⟩

end Cell

/-- A finite, dependent sequence of reads. Only word indices influence
the traversal. Raw byte lengths remain available to the user formula. -/
inductive Walk (α : Type) where
  | done (result : α)
  | fail (reason : String)
  | expect (pointer : U256 × U256) (next : Walk α)
  | read (axis : Axis) (next : Nat → Walk α)

namespace Walk

protected def bind (x : Walk α) (f : α → Walk β) : Walk β :=
  match x with
  | .done a => f a
  | .fail msg => .fail msg
  | .expect p next => .expect p (next.bind f)
  | .read a next => .read a (fun i => (next i).bind f)

instance : Monad Walk where
  pure := .done
  bind := Walk.bind

def locate (data : ByteArray) : Walk α → Cell
  | .done _ | .fail _ => {}
  | .expect p t => (t.locate data).guard p
  | .read a next =>
    let i := a.pick data
    (next i).locate data |>.add a i

structure Cover (q : Walk α) (limit : Nat) where
  cells : List Cell
  full : ∀ d, q.locate d ∈ cells
  fits : cells.length ≤ limit

private def tooMany := "Too many input regions. Reduce the maxima or increase regions."

private structure Batch (a : Axis) (next : Nat → Walk α) (indices : List Nat) (limit : Nat) where
  cells : List Cell
  full : ∀ i ∈ indices, ∀ d, ((next i).locate d).add a i ∈ cells
  fits : cells.length ≤ limit

private def gather (a : Axis) (next : Nat → Walk α)
    (visit : ∀ i limit, Except String (Cover (next i) limit)) :
    (indices : List Nat) → (limit : Nat) → Except String (Batch a next indices limit)
  | [], _ => .ok ⟨[], by simp, Nat.zero_le _⟩
  | i :: rest, limit => do
    let front ← visit i limit
    let back ← gather a next visit rest (limit - front.cells.length)
    return ⟨front.cells.map (Cell.add a i) ++ back.cells, by
      intro j mem d
      rcases List.mem_cons.mp mem with rfl | h
      · exact List.mem_append_left _ (List.mem_map_of_mem (front.full d))
      · exact List.mem_append_right _ (back.full j h d), by
      rw [List.length_append, List.length_map]
      have := front.fits
      have := back.fits
      omega⟩

/-- Stop before building a product larger than the search budget. -/
def cover : (q : Walk α) → (limit : Nat) → Except String (Cover q limit)
  | .fail msg, _ => throw msg
  | .done _, limit => do
    if ok : 1 ≤ limit then return ⟨[{}], fun _ => List.mem_singleton_self _, ok⟩
    else throw tooMany
  | .expect p next, limit => do
    let tail ← next.cover limit
    return ⟨tail.cells.map (Cell.guard p), fun d => List.mem_map_of_mem (tail.full d),
      by simpa using tail.fits⟩
  | .read a next, limit => do
    let width := a.last + 1 - a.first
    if width > limit then throw tooMany
    let all ← gather a next (fun i n => (next i).cover n) (List.range' a.first width) limit
    return ⟨all.cells, fun d => all.full (a.pick d) (by
      rw [List.mem_range'_1]
      unfold Axis.pick width Axis.first
      omega) d, all.fits⟩
termination_by structural q _ => q

end Walk

end Omegyu.Resources
