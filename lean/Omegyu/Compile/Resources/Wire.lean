import Omegyu.Compile.Resources.Domain

/-!
# Relating typed ABI encodings to the measured arguments

A trace lists the raw counts in wire traversal order. An array can
contribute several observations to the same formula argument.
-/

namespace Omegyu.Resources

open Evm.Gas Measure

private theorem clipped (a : Axis) (n : Nat) :
    (BitVec.ofNat 256 (min (min (max n a.span.lo) a.span.hi) (2^256 - 1))).toNat =
      min (min (max n a.span.lo) a.span.hi) (2^256 - 1) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem Axis.accepts (a : Axis) {data : ByteArray}
    (small : a.span.Contains (Stack.load data a.offset).toNat) :
    (a.window (a.pick data)).Accepts data := by
  obtain ⟨lo, hi⟩ := small
  have lower := a.units.monotone lo
  have upper := a.units.monotone hi
  have fits := (Stack.load data a.offset).isLt
  have bounds := a.units.range (Stack.load data a.offset).toNat
  have idx : a.pick data = a.units.index (Stack.load data a.offset).toNat := by
    unfold pick first last
    omega
  simp only [Stack.Window.Accepts, idx, window, BitVec.le_def, clipped]
  omega

/-- Check both endpoints in bytes even when several lengths occupy the same word.
Removing the lower clamp from the window broke this proof. -/
theorem Axis.accepts_iff (a : Axis) {data : ByteArray} (ordered : a.span.lo ≤ a.span.hi)
    (fits : a.span.hi < 2^256) :
    (a.window (a.pick data)).Accepts data ↔ a.span.Contains (Stack.load data a.offset).toNat := by
  refine ⟨fun ok => ?_, a.accepts⟩
  simp only [Stack.Window.Accepts, window, BitVec.le_def, clipped] at ok
  unfold Span.Contains
  omega

private def Cell.Valid (c : Cell) (data : ByteArray) : Prop :=
  (∀ p ∈ c.pointers, Stack.load data p.1 = p.2) ∧
  (∀ x ∈ c.reads, x.2.Accepts data)

private theorem Cell.Valid.select {c : Cell} {sig : Sig} {data : ByteArray}
    (valid : c.Valid data) (method : (Route.method sig).Selects data) :
    (c.route sig).Selects data := by
  obtain ⟨ps, ws⟩ := valid
  have heads : (c.pointers.foldl (fun r p => r.wordEq p.1 p.2)
      (Route.method sig)).Selects data := by
    generalize Route.method sig = base at *
    generalize c.pointers = pointers at ps ⊢
    induction pointers generalizing base with
    | nil => exact method
    | cons p rest ih =>
      exact ih _ (Route.wordEq_iff.mpr ⟨method, ps p List.mem_cons_self⟩)
        (fun q mem => ps q (List.mem_cons_of_mem _ mem))
  unfold route
  generalize c.reads = reads at ws ⊢
  induction reads with
  | nil => exact heads
  | cons x rest ih =>
    exact ⟨ih (fun q mem => ws q (List.mem_cons_of_mem _ mem)), ws x List.mem_cons_self⟩

namespace Walk

def Encodes (ws : List U256) : Walk α → List (Nat × Nat) → Prop
  | .done _, xs => xs = []
  | .fail _, _ => False
  | .expect p next, xs => WordAt ws p.1 p.2 ∧ next.Encodes ws xs
  | .read a next, (i, n) :: xs =>
    i = a.coord ∧ WordAt ws a.offset (BitVec.ofNat 256 n) ∧ n < 2^256 ∧ a.span.Contains n ∧
      (next (a.units.index n)).Encodes ws xs
  | .read .., [] => False

variable {q : Walk α} {ws : List U256} {xs : List (Nat × Nat)}

theorem Encodes.read {a : Axis} {next : Nat → Walk α} {n k : Nat}
    (entry : WordAt ws a.offset (BitVec.ofNat 256 n))
    (small : n < 2^256) (le : a.span.Contains n) (idx : a.units.index n = k)
    (rest : (next k).Encodes ws xs) :
    (Walk.read a next).Encodes ws ((a.coord, n) :: xs) :=
  ⟨rfl, entry, small, le, idx.symm ▸ rest⟩

private theorem observe (sig : Sig) (h : q.Encodes ws xs) :
    let d := (Request.method sig ws).data
    (q.locate d).Valid d ∧ (q.locate d).values d = xs := by
  induction q generalizing xs with
  | done =>
    rw [Encodes] at h
    simp [locate, Cell.Valid, Cell.values, h]
  | fail => contradiction
  | expect p next ih =>
    obtain ⟨atHead, rest⟩ := h
    obtain ⟨⟨ps, rs⟩, eq⟩ := ih rest
    refine ⟨⟨?_, rs⟩, eq⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact atHead.load sig
    · exact ps x later
  | read a next ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨i, n⟩ := x
      obtain ⟨rfl, entry, small, le, tail⟩ := h
      let d := (Request.method sig ws).data
      have read : (Stack.load d a.offset).toNat = n := by
        rw [entry.load sig, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      have idx : a.pick d = a.units.index n := by
        have lower := a.units.monotone le.1
        have upper := a.units.monotone le.2
        rw [Axis.pick, read, Axis.first, Axis.last]
        omega
      obtain ⟨⟨ps, rs⟩, eq⟩ := ih (a.pick d) (by rw [idx]; exact tail)
      refine ⟨⟨ps, ?_⟩, ?_⟩
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact a.accepts (data := d) (read.symm ▸ le)
        · exact rs x later
      · change (a.coord, (Stack.load d a.offset).toNat) :: _ = _
        rw [read]
        exact congrArg (List.cons _) eq

theorem Encodes.select {sig : Sig} (h : q.Encodes ws xs) (arity : Nat)
    (fits : (Request.method sig ws).data.size < 2^256) :
    let d := (Request.method sig ws).data
    ((q.locate d).route sig).Selects d ∧ (q.locate d).point arity d = Cell.totals arity xs := by
  obtain ⟨valid, values⟩ := observe sig h
  refine ⟨valid.select ?_, congrArg (Cell.totals arity) values⟩
  rw [Route.method_iff fits, Request.data, ByteArray.size_append, size_selectorBytes,
    ByteArray.extract_append_eq_left (size_selectorBytes _ _).symm, ofBytes_selectorBytes]
  exact ⟨Nat.le_add_right .., rfl⟩

end Walk
end Omegyu.Resources
