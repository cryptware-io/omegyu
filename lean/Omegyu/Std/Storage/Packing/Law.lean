import Omegyu.Std.Storage.Packing.Sequence.Capacity
import Omegyu.Std.Storage.Packing.Generic.Projection.Law
import Omegyu.Std.Storage.Packing.Product.Law
import Omegyu.Std.Storage.Packing.Whole.Law
import Omegyu.Std.Storage.Packing.Mixed.Law
import Omegyu.Std.Storage.Packing.Cells.Law
import Omegyu.Std.Storage.Packing.Reservation.Law
import Omegyu.Std.Storage.Packing.Total
import Omegyu.Std.Storage.Packing.Convert.Law
import Omegyu.Logic.Simp

/-!
# Laws of a packed storage word

The field read after a write has the new value. Every other field and each
bit outside the write survives, including unused bits. The proof applies at
any resolved word in either region.

Mutations checked in isolated modules:
* Accepting a field ending at bit 257 breaks `Field.fits`.
* Allowing one bit of overlap breaks `apart` and `read_other`.
* A zero mask breaks `bit_put`, on which `read_put` and `read_other` depend.
* Shifting a read by one extra bit breaks `load_run`.
* Keeping only the selected bits before insertion breaks `set_run`,
  which `set_fields` uses to relate the command to all projections.
-/

namespace Omegyu.Std.Packing

/-- All ordinary DSL value layouts round-trip with no range hypothesis.
The narrowing of a recursive child uses a separate checked format. -/
theorem layout_roundtrip (t : Ty) (x : t.denote) :
    (layout t).decode ((layout t).encode x) = x :=
  (layout t).decode_encode (layout_total t x)

variable {n : Fin 257} {s : Member Ty.denote n} {loc : Place (.value .u256)}
  {c : Context} {st : State} {ι : Operand} {ρ : Ty}

/-- A load passes the selected bits to the continuation without changing state. -/
theorem load_run (atWord : s.word.eval c = .ok loc)
    (k : Expr Ty.denote (.uint n) → Stmt Ty.denote ι ρ) :
    (s.load ρ k).run c st = (k (.var (s.field.read (st.get loc)))).run c st := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok atWord
  have bound : s.field.offset < 2 ^ 256 := by have := s.field.fits; omega
  simp only [Member.load, Field.extract, evm_simp, hpath, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat]
  change (k (.var ((st.read s.word.region s.word.name path .u256 >>>
      (BitVec.ofNat 256 s.field.offset).toNat).setWidth n.val))).run c st = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  rfl

/-- A write updates just the word containing the field. -/
theorem set_run (atWord : s.word.eval c = .ok loc)
    {e : Expr Ty.denote (.uint n)} {x : BitVec n.val} (value : e.eval c = .ok x)
    (k : Unit → Stmt Ty.denote ι ρ) :
    (s.set e ρ k).run c st = (k ()).run c (st.set loc (s.field.put (st.get loc) x)) := by
  obtain ⟨path, hpath, rfl⟩ := Ref.eval_ok atWord
  have bound : s.field.offset < 2 ^ 256 := by have := s.field.fits; omega
  simp only [Member.set, Field.replace, evm_simp, hpath, value, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  unfold Field.put
  split
  · rfl
  · next far =>
    rw [BitVec.shiftLeft_eq_zero (show 256 ≤ s.field.offset by omega)]
    rfl

/-- The updated field and every other projection of the word, after the write. -/
theorem set_fields (atWord : s.word.eval c = .ok loc)
    {e : Expr Ty.denote (.uint n)} {x : BitVec n.val} (value : e.eval c = .ok x)
    (k : Unit → Stmt Ty.denote ι ρ) :
    ∃ st', (s.set e ρ k).run c st = (k ()).run c st' ∧
      s.field.read (st'.get loc) = x ∧
      ∀ {m} (g : s.plan.Field m), s.field.index ≠ g.index →
        g.read (st'.get loc) = g.read (st.get loc) := by
  refine ⟨_, set_run atWord value k, ?_⟩
  have same (w : U256) : (st.set loc w).get loc = w :=
    State.read_write_same _ _ _ _ _ _ (by trivial)
  rw [same]
  exact ⟨Field.read_put _ _ _, fun g ne => Field.read_other ne _ _⟩

end Omegyu.Std.Packing
