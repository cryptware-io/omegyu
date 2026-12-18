import Omegyu.Compile.Law.Lower.CompareBuffer
import Omegyu.Compile.Law.Codec.Words

/-!
# Arrays and byte sequences

Arrays compare the elements themselves. Byte sequences compare their
canonical packed words and the exact byte length. The latter distinguishes
trailing zero bytes from padding.
-/

namespace Omegyu.Compile.Sim.Comparison

open LowerM

theorem array {a : Ty} {one} (ih : CompareLaw a one) :
    CompareLaw (.array a) (fun us vs use => do
      sameBuffer a.size id one (← oneWord "an array" us) (← oneWord "an array" vs) use) := by
  intro c lo xs ys us vs g pre stable ru rv clear reps post use cont
  refine Sat.bind (oneWord_sat fun p ep => Sat.bind (oneWord_sat fun q eq => ?_))
  subst ep eq
  have law := sameBuffer_law (xs := xs) (ys := ys) ih id xs.length ys.length id stable ru rv clear
  have result : decide (xs.length = ys.length ∧ xs = ys) = decide (xs = ys) :=
    decide_eq_decide.mpr ⟨And.right, fun h => ⟨congrArg _ h, h⟩⟩
  refine law ?_ use ?_
  · intro s m hp
    obtain ⟨hx, hy⟩ := reps s m hp
    simp only [Rep, Leaves, List.map_cons, List.map_nil, List.singleton_inj] at hx hy
    obtain ⟨_, rfl, lx, tx, b, ex, bx⟩ := hx
    obtain ⟨_, rfl, ly, ty, _, ey, bys⟩ := hy
    refine ⟨⟨lx, tx, b, bx⟩, ⟨ly, ty, b, bys⟩, ex, ey, ex ▸ BitVec.isLt _, ?_⟩
    intro e h
    rw [← h]
    simp
  · rw [result]
    exact cont

theorem wordsOf_eval (c : Ir.Context) (ρ : Ir.Vars) (e : Ir.Expr) {n : Nat}
    (length : (e.eval c ρ).toNat = n) (small : n < 2 ^ 64) :
    (wordsOf e).eval c ρ = BitVec.ofNat 256 ((n + 31) / 32) := by
  have val : e.eval c ρ = BitVec.ofNat 256 n := by rw [← length]; simp
  change Ir.Op2.eval .shr (BitVec.ofNat 256 5) (e.eval c ρ + BitVec.ofNat 256 31) = _
  rw [Codec.shr_lit _ _ (by decide), val, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem packed {lo : Nat} {m : Ir.Machine} {p : U256} {bs : List UInt8}
    (h : Text m.memory lo m.heap p.toNat bs) :
    BufferAt lo .u256 (Bytes.pack bs) p m ∧ (m.memory.loadWord p.toNat).toNat = bs.length ∧
      bs.length < 2 ^ 64 := by
  obtain ⟨low, top, high, len, words⟩ := h
  have small : bs.length < 2 ^ 64 := by omega
  refine ⟨⟨low, ?_, high, ?_⟩, ?_, small⟩
  · rw [Bytes.length_pack]
    exact top
  · intro i lt
    revert lt
    rw [← words]
    intro lt
    simp only [wordsAt, List.getElem_map, List.getElem_range, Ty.u256, Ty.size,
      Leaves, Ty.encode, BitVec.setWidth_eq, Nat.mul_one]
    simp
  · rw [len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem bytes_eq (xs ys : List UInt8) :
    decide (xs.length = ys.length ∧ Bytes.pack xs = Bytes.pack ys) = decide (xs = ys) := by
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨len, same⟩
    calc
      xs = (Bytes.unpack (Bytes.pack xs)).take xs.length := (Bytes.take_unpack_pack xs).symm
      _ = ys := by rw [len, same, Bytes.take_unpack_pack]
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem text {c : Ir.Context} {lo : Nat} (xs ys : List UInt8)
    (us vs : List Ir.Expr) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (stable : Codec.Stable g.nextVar pre) (ru : Reads g.nextVar us) (rv : Reads g.nextVar vs)
    (clear : ∀ cells, c.cells = some cells → cells.hi ≤ lo)
    (reps : ∀ s m, pre s m → Rep c s.vars m lo .bytes xs us ∧ Rep c s.vars m lo .bytes ys vs) :
    Flag c g pre (fun use => do
      sameBuffer 1 wordsOf equalWord (← oneWord "a byte string" us)
        (← oneWord "a byte string" vs) use) (decide (xs = ys)) := by
  intro post use cont
  refine Sat.bind (oneWord_sat fun p ep => Sat.bind (oneWord_sat fun q eq => ?_))
  subst ep eq
  have lengths : xs.length = ys.length → (Bytes.pack xs).length = (Bytes.pack ys).length := by
    simp only [Bytes.length_pack]
    intro h
    rw [h]
  refine sameBuffer_law (a := .u256) (xs := Bytes.pack xs) (ys := Bytes.pack ys)
    (equalWord_law .u256 rfl (fun _ _ _ _ _ h => h)) wordsOf xs.length ys.length lengths
    stable ru rv clear ?_ use ?_
  · intro s m hp
    obtain ⟨hx, hy⟩ := reps s m hp
    simp only [Rep, Leaves, List.map_cons, List.map_nil, List.singleton_inj] at hx hy
    obtain ⟨_, rfl, x⟩ := hx
    obtain ⟨_, rfl, y⟩ := hy
    obtain ⟨bx, ex, small⟩ := packed (m := m) x
    obtain ⟨bys, ey, _⟩ := packed (m := m) y
    rw [Bytes.length_pack]
    exact ⟨bx, bys, ex, ey, by omega, fun e h => wordsOf_eval c s.vars e h small⟩
  · rw [bytes_eq]
    exact cont

end Omegyu.Compile.Sim.Comparison
