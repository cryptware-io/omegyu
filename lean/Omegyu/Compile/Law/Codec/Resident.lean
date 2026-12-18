import Omegyu.Compile.Law.Codec.Grow

/-!
# Memory used by a decoded value

A decoder can return a pointer into its input or allocate new data. Between
those two ranges the enclosing array can still be writing its own element
slots. `Resident` records independence from that gap without imposing an
order on the pointers in the value.

Mutation checks on `Buffer.Keeps`. Dropping the input range, excluding the
first fresh byte or excluding the last byte below the heap breaks both
`Resident.range` and `Resident.array`. The decoder still rejects the stride,
continuation, initial cursor and count mutations recorded with its loop.
-/

namespace Omegyu.Compile.Codec

open Sim

/-- The part of memory the decoder may borrow. An empty interval suffices
for calldata, whose bytes are copied when needed. -/
structure Buffer where
  lo : Nat
  stop : Nat

/-- The input and all new allocations are above any guarded cells. -/
structure Buffer.Safe (buf : Buffer) (c : Ir.Context) (fresh : Nat) : Prop where
  low : buf.lo ≤ fresh
  end_ : buf.stop ≤ fresh
  clear : ∀ cells, c.cells = some cells → cells.hi ≤ buf.lo

theorem Buffer.Safe.later {buf : Buffer} {c : Ir.Context} {f f' : Nat}
    (safe : buf.Safe c f) (le : f ≤ f') : buf.Safe c f' :=
  ⟨Nat.le_trans safe.low le, Nat.le_trans safe.end_ le, safe.clear⟩

/-- Bytes of the input buffer or of allocations from `fresh` on, below
the heap and above the lower bound of the value representation. -/
def Buffer.Keeps (buf : Buffer) (fresh heap i : Nat) : Prop :=
  buf.lo ≤ i ∧ i < heap ∧ (i < buf.stop ∨ fresh ≤ i)

/-- The leaves still represent the value after any change outside both
ranges. This includes changes to an enclosing array's element slots. -/
def Resident (buf : Buffer) (fresh : Nat) (M : Ir.Memory) (heap : Nat) (τ : Ty)
    (x : τ.denote) (ws : List U256) : Prop :=
  ∀ M' : Ir.Memory, (∀ i, buf.Keeps fresh heap i → M i = M' i) →
    Leaves M' buf.lo heap τ x ws

/-- The same footprint for all the leaves of a tuple. -/
def ResidentAll (buf : Buffer) (fresh : Nat) (M : Ir.Memory) (heap : Nat) (τs : List Ty)
    (xs : Values τs) (ws : List U256) : Prop :=
  ∀ M' : Ir.Memory, (∀ i, buf.Keeps fresh heap i → M i = M' i) →
    LeavesAll M' buf.lo heap τs xs ws

/-- The expressions for the value's leaves, with their memory footprint. -/
abbrev Decoded (buf : Buffer) (c : Ir.Context) (ρ : Ir.Vars) (m : Ir.Machine)
    (fresh : Nat) (τ : Ty) (x : τ.denote) (ws : List Ir.Expr) : Prop :=
  Resident buf fresh m.memory m.heap τ x (ws.map (·.eval c ρ))

variable {buf : Buffer} {fresh heap : Nat} {M : Ir.Memory} {τ : Ty} {x : τ.denote}
  {ws : List U256} {τs : List Ty} {xs : Values τs}

theorem Resident.leaves (held : Resident buf fresh M heap τ x ws) :
    Leaves M buf.lo heap τ x ws :=
  held M fun _ _ => rfl

theorem ResidentAll.leaves (held : ResidentAll buf fresh M heap τs xs ws) :
    LeavesAll M buf.lo heap τs xs ws :=
  held M fun _ _ => rfl

/-- Data in one contiguous range may be borrowed from the original input
or held in a fresh allocation. -/
theorem Resident.range {p end_ : Nat} (low : buf.lo ≤ p) (top : end_ ≤ heap)
    (high : heap < 2 ^ 64) (inside : end_ ≤ buf.stop ∨ fresh ≤ p)
    (held : Leaves M p end_ τ x ws) : Resident buf fresh M heap τ x ws := by
  intro M' agree
  exact Leaves.lower low τ x _ (Leaves.grow (fun i l h =>
    agree i ⟨by omega, by omega, by omega⟩) top high τ x ws held)

/-- Growing the heap and changing any bytes outside the two ranges keeps
a decoded value. -/
theorem Resident.grow {M' : Ir.Memory} {heap' : Nat} (held : Resident buf fresh M heap τ x ws)
    (agree : ∀ i, buf.Keeps fresh heap i → M i = M' i)
    (le : heap ≤ heap') (high : heap' < 2 ^ 64) : Resident buf fresh M' heap' τ x ws := by
  intro M'' more
  have old := held M'' fun i keep => (agree i keep).trans
    (more i ⟨keep.1, Nat.lt_of_lt_of_le keep.2.1 le, keep.2.2⟩)
  exact Leaves.grow (fun _ _ _ => rfl) le high τ x ws old

/-- Assemble an array in a fresh allocation. Its elements may also point
back into the input, which ends before this allocation. -/
theorem Resident.array {p : Nat} {vs : List τ.denote}
    (low : buf.lo ≤ p) (start : fresh ≤ p)
    (top : p + 32 + 32 * τ.size * vs.length ≤ heap) (high : heap < 2 ^ 64)
    (count : (M.loadWord p).toNat = vs.length)
    (each : ∀ i (lt : i < vs.length),
      Resident buf (p + 32 + 32 * τ.size * vs.length) M heap τ vs[i]
        (wordsAt M (p + 32 + 32 * τ.size * i) τ.size)) :
    Resident buf fresh M heap (.array τ) vs [BitVec.ofNat 256 p] := by
  intro M' agree
  refine ⟨_, rfl, ?_, ?_, high, ?_, ?_⟩
  all_goals rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show p < 2 ^ 256 by omega)]
  · exact low
  · exact top
  · rw [← loadWord_agree (M := M) fun i l h => agree i ⟨by omega, by omega, .inr (by omega)⟩]
    exact count
  · intro i lt
    have within := Nat.mul_le_mul_left (32 * τ.size) lt
    rw [Nat.mul_succ] at within
    rw [← wordsAt_agree (M := M) fun j l h => agree j ⟨by omega, by omega, .inr (by omega)⟩]
    exact each i lt M' fun j h => agree j ⟨h.1, h.2.1, h.2.2.imp_right (by omega)⟩

end Omegyu.Compile.Codec
