import Omegyu.Compile.Law.Lower.StorageHeader
import Omegyu.Compile.Law.Lower.StorageCopy
import Omegyu.Compile.Law.Lower.StoredPlace
import Omegyu.Compile.Law.Lower.CompareValues
import Omegyu.Compile.Law.Codec.Join

/-!
# A header and the words behind it

The hash separation premise protects the header while the payload is
written, including the payloads of nested array elements. Hashing the
slot itself uses only the first word of scratch.
-/

namespace Omegyu.Compile.Sim

namespace Image

variable {h base : U256} {a : Image} {r : Region} {m m' : Ir.Machine}

theorem one {t : Slot.Trace} {w : U256} :
    row [h] t w ↔ t = ([], 0) ∧ w = h := by
  obtain ⟨hs, _ | i⟩ := t <;> simp [row, eq_comm]

theorem Installed.one (ok : (row [h]).Installed r base m) : region m r base = h := by
  simpa only [Slot.reach_nil] using ok ([], 0) h ⟨rfl, rfl⟩

theorem Installed.header (ok : (Image.header h a).Installed r base m) :
    region m r base = h ∧ a.Installed r (keccakWords [base]) m := by
  refine ⟨Installed.one (fun t w cell => ok t w (.inl cell)), ?_⟩
  intro u w cell
  have eq := ok _ _ (.inr ⟨u, rfl, cell⟩)
  rw [Slot.reach_hop] at eq
  exact eq

theorem Separated.body (sep : (header h a).Separated base) :
    a.Separated (keccakWords [base]) := by
  intro t w cell u v other same
  have eq := sep _ _ (.inr ⟨t, rfl, cell⟩) _ _ (.inr ⟨u, rfl, other⟩)
    (by rw [Slot.reach_hop, Slot.reach_hop]; exact same)
  simp only [Prod.mk.injEq, List.cons.injEq, true_and] at eq
  exact Prod.ext eq.1 eq.2

theorem Separated.apart (sep : (header h a).Separated base) :
    ∀ t w, a t w → base ≠ Slot.reach keccakWords (keccakWords [base]) t := by
  intro t w cell same
  have eq := sep ([], 0) h (.inl ⟨rfl, rfl⟩) _ _ (.inr ⟨t, rfl, cell⟩)
    (by rw [Slot.reach_nil, Slot.reach_hop]; exact same)
  simp at eq

theorem Writes.one (r : Region) (base h : U256) (m : Ir.Machine) :
    (row [h]).Writes r base m (m.put r base h) := by
  refine ⟨?_, ?_, by cases r <;> rfl, by cases r <;> rfl, by cases r <;> rfl⟩
  · intro t w cell
    obtain ⟨rfl, rfl⟩ := Image.one.mp cell
    simp [Slot.reach_nil, region_put]
  · intro r' k other
    rw [region_put]
    split
    · next hr =>
      have ne := other hr ([], 0) h ⟨rfl, rfl⟩
      rw [Slot.reach_nil] at ne
      simp [ne, hr]
    · rfl

theorem Writes.header (sep : (Image.header h a).Separated base) {M : Ir.Memory}
    (body : a.Writes r (keccakWords [base]) {m.put r base h with memory := M} m') :
    (Image.header h a).Writes r base m m' := by
  have head := Writes.one r base h m
  refine ⟨?_, ?_, body.balance.trans head.balance, body.others.trans head.others,
    body.logs.trans head.logs⟩
  · rintro t w (here | ⟨u, rfl, there⟩)
    · obtain ⟨rfl, rfl⟩ := Image.one.mp here
      rw [Slot.reach_nil, body.outside r base (fun _ => sep.apart)]
      cases r <;> simp [region, Ir.Machine.put]
    · rw [Slot.reach_hop]
      exact body.installed _ _ there
  · intro r' k other
    rw [body.outside r' k ?_]
    · have old := head.outside r' k fun hr t w cell => other hr t w (.inl cell)
      cases r' <;> exact old
    · intro hr t w cell
      have ne := other hr _ _ (.inr ⟨t, rfl, cell⟩)
      rw [Slot.reach_hop] at ne
      exact ne

end Image

namespace StorageHeader

theorem text_word {bs : List UInt8} {M : Ir.Memory} {lo heap P : Nat}
    (text : Text M lo heap P bs) (nonempty : 0 < bs.length) :
    M.loadWord (P + 32) = Bytes.toWord bs := by
  have eq := congrArg (·[0]?) text.2.2.2.2
  have pos : 0 < (bs.length + 31) / 32 := by omega
  simpa [wordsAt, Bytes.pack, List.getElem?_map, List.getElem?_range pos] using eq

theorem run_hash {S : Setting} {s : Ir.Scope} {m : Ir.Machine} {slot : Ir.Expr}
    {base : U256} (room : 32 ≤ S.lo) (heap : Heap S.c S.lo m)
    (at_ : slot.eval S.c s.vars = base) (v : Ir.Var) (k : Ir.Code) :
    (Ir.Code.mstore (lit 0) slot (.keccak v (lit 0) (lit 32) k)).run S.c s m =
      k.run S.c { s with vars := s.vars.set v (keccakWords [base]) }
        { m with memory := m.memory.write 0 (wordBytes [base]) } := by
  have h := Setting.run_hashWords (S := S) (s := s) (v := v) (code := k) (xs := [slot])
    (by simpa using room) heap
  simp only [List.map_cons, List.map_nil, at_] at h
  exact h

theorem scratch {M : Ir.Memory} {lo : Nat} (room : 32 ≤ lo) (base : U256) :
    ∀ i, lo ≤ i → M i = M.write 0 (wordBytes [base]) i := by
  intro i hi
  exact (Ir.Memory.write_apart _ (.inr (by rw [size_wordBytes]; simp; omega))).symm

end StorageHeader
end Omegyu.Compile.Sim
