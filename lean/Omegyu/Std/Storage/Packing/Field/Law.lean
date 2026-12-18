import Omegyu.Std.Storage.Packing
import Omegyu.Logic.Result

/-!
# A field inside one slot

Both the expression codec and the storage projections use the same
checked field. The evaluation lemmas work on arbitrary expressions.
-/

namespace Omegyu.Std.Packing

variable {p : Packing} {n m : Fin 257}

namespace Field

/-- Distinct field indices select disjoint bit ranges. -/
theorem apart {f : p.Field n} {g : p.Field m} (ne : f.index ≠ g.index) :
    Bits.Apart ⟨f.offset, n.val⟩ ⟨g.offset, m.val⟩ := by
  have h := List.pairwise_iff_getElem.mp p.apart
  rw [← f.selected, ← g.selected]
  rcases Nat.lt_trichotomy f.index.val g.index.val with lt | eq | gt
  · exact h _ _ f.index.isLt g.index.isLt lt
  · exact False.elim (ne (Fin.ext eq))
  · have rev := h _ _ g.index.isLt f.index.isLt gt
    rcases rev with before | before | empty | empty
    · exact .inr (.inl before)
    · exact .inl before
    · exact .inr (.inr (.inr empty))
    · exact .inr (.inr (.inl empty))

theorem bit_put (f : p.Field n) (w : U256) (x : BitVec n.val) {i : Nat} (hi : i < 256) :
    (f.put w x).getLsbD i =
      if f.offset ≤ i ∧ i < f.offset + n.val then
        x.getLsbD (i - f.offset)
      else w.getLsbD i := by
  simp only [put, mask, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi,
    show i - f.offset < 256 by omega, decide_true, Bool.true_and]
  by_cases lo : i < f.offset
  · simp [lo, Nat.not_le.mpr lo]
  · by_cases hi' : i < f.offset + n.val
    · simp [lo, hi', Nat.le_of_not_lt lo, show i - f.offset < n.val by omega]
    · have ge : n.val ≤ i - f.offset := by omega
      simp [lo, hi', Nat.not_lt.mpr ge, BitVec.getLsbD_of_ge x _ ge]

theorem read_put (f : p.Field n) (w : U256) (x : BitVec n.val) :
    f.read (f.put w x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := f.fits
  simp [read, BitVec.getLsbD_ushiftRight, hi,
    bit_put f w x (i := f.offset + i) (by omega)]

theorem read_other {f : p.Field n} {g : p.Field m} (ne : f.index ≠ g.index)
    (w : U256) (x : BitVec n.val) :
    g.read (f.put w x) = g.read w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := g.fits
  have disjoint := apart ne
  simp only [Bits.Apart] at disjoint
  have outside : ¬(f.offset ≤ g.offset + i ∧
      g.offset + i < f.offset + n.val) := by omega
  simp [read, BitVec.getLsbD_ushiftRight, hi,
    bit_put f w x (i := g.offset + i) (by omega), outside]

theorem extract_eval (f : p.Field n) {c : Context}
    {e : Expr Ty.denote .u256} {w : U256} (h : e.eval c = .ok w) :
    (f.extract e).eval c = .ok (f.read w) := by
  have bound : f.offset < 2 ^ 256 := by have := f.fits; omega
  simp only [extract, Expr.eval, h, bind, Except.bind, pure, Except.pure, BinOp.eval,
    UnOp.eval, Integer.toInt, Integer.ofInt, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  change Except.ok ((w >>> (BitVec.ofNat 256 f.offset).toNat).setWidth n.val) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  rfl

theorem extract_var (f : p.Field n) (w : U256) (c : Context) :
    (f.extract (.var w)).eval c = .ok (f.read w) :=
  f.extract_eval rfl

theorem replace_eval (f : p.Field n) {c : Context}
    {e : Expr Ty.denote .u256} {w : U256} (hw : e.eval c = .ok w)
    {a : Expr Ty.denote (.uint n)} {x : BitVec n.val} (hx : a.eval c = .ok x) :
    (f.replace e a).eval c = .ok (f.put w x) := by
  have bound : f.offset < 2 ^ 256 := by have := f.fits; omega
  simp only [replace, Expr.eval, hw, hx, bind, Except.bind, pure, Except.pure, BinOp.eval,
    UnOp.eval, Integer.toInt, Integer.ofInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  unfold put
  split
  · rfl
  · next far =>
    rw [BitVec.shiftLeft_eq_zero (show 256 ≤ f.offset by omega)]
    rfl

end Field

end Omegyu.Std.Packing
