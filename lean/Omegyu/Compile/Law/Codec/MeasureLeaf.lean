import Omegyu.Compile.Law.Codec.MeasureBasic

/-!
# Measuring a string or an array

The size of a component includes its head in its parent. For the
hash formats this is just the number of serialized words. A string
or array supplies its length from the same pointer used by the writer.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

def Format.words (fmt : Format) (a : Ty) (x : a.denote) : Nat :=
  match fmt with
  | .abi => a.headSize + tailWords a x
  | .key => (a.encode x).length
  | .topic => (a.inPlace x).length

def MeasureLaw (fmt : Format) (a : Ty) : Prop :=
  ∀ x : a.denote, Measures (measure fmt a) (fun M lo heap => Leaves M lo heap a x)
    (fmt.words a x)

variable {a : Ty} {fmt : Format}

theorem Format.static_words (fmt : Format) (fixed : a.dynamic = false) (x : a.denote) :
    fmt.words a x = a.size := by
  cases fmt <;> simp [Format.words, Ty.headSize, tailWords, fixed,
    inPlace_static a fixed, Ty.length_encode a x fixed]

theorem Format.small_header (fmt : Format) : fmt.header ≤ 2 := by
  cases fmt <;> decide

abbrev BufferMeasure := Ir.Expr → Ir.Expr → Cursor

def MeasuresBuffer (body : BufferMeasure) (held : ResidentAt) (L N : Nat) : Prop :=
  ∀ ⦃c : Ir.Context⦄ ⦃post : Lowering → Ir.Outcome → Prop⦄ (p n at_ : Ir.Expr)
    (P B lo : Nat) (use : Ir.Expr → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop), AllowsLimits post → Stable g.nextVar pre →
    Sim.Reads g.nextVar [p] → Sim.Reads g.nextVar [n] → Sim.Reads g.nextVar [at_] →
    (∀ s m, pre s m → p.eval c s.vars = BitVec.ofNat 256 P ∧
      n.eval c s.vars = BitVec.ofNat 256 L ∧ at_.eval c s.vars = BitVec.ofNat 256 B ∧
      B < 2 ^ 64 ∧ held m.memory lo m.heap P ∧ (∀ cell, c.cells = some cell → cell.hi ≤ lo)) →
    (∀ stop g₁, g.Le g₁ → Sim.Reads g₁.nextVar [stop] →
      Sat (use stop) g₁ fun k g₂ => Does c k (Measured c pre (B + 32 * N) stop) (post g₂)) →
    Sat (body p n at_ use) g fun code g' => Does c code pre (post g')

theorem measure_buffer {held : ResidentAt} {body : BufferMeasure} {L N : Nat}
    (what : String) (header : ∀ M lo heap P, held M lo heap P →
      lo ≤ P ∧ M.loadWord P = BitVec.ofNat 256 L)
    (law : MeasuresBuffer body held L N) :
    Measures (measureBuffer what body)
      (fun M lo heap ls => ∃ p : U256, ls = [p] ∧ held M lo heap p.toNat) N := by
  intro c post ws at_ ls B lo use g pre oom stable reads dest eval cont
  let P := (ls.headD 0).toNat
  unfold measureBuffer
  refine Sat.bind (oneWord_sat fun p eq => ?_)
  subst ws
  have src : ∀ s m, pre s m → p.eval c s.vars = BitVec.ofNat 256 P ∧
      (p.eval c s.vars).toNat = P ∧ held m.memory lo m.heap P := by
    intro s m hp
    obtain ⟨_, _, vals, ⟨ptr, eq, h⟩, _⟩ := eval s m hp
    simp only [List.map_cons, List.map_nil, eq, List.cons.injEq, and_true] at vals
    unfold P
    rw [vals, eq]
    exact ⟨by simp, rfl, h⟩
  refine Sat.bind (Sat.freshVar_le fun g₁ le next => ?_)
  let loaded (s : Ir.Scope) (m : Ir.Machine) := pre s m ∧
    (Ir.Expr.var g.nextVar).eval c s.vars = BitVec.ofNat 256 L
  have rn : Sim.Reads g₁.nextVar [.var g.nextVar] := Reads.var (by rw [next]; omega)
  refine Sat.bind ((law p _ at_ P B lo use g₁ loaded oom
    (Stable.and (stable.mono le.vars) (Stable.eval rn _))
    (reads.mono le.vars) rn (dest.mono le.vars) ?_ ?_).mono
      fun _ _ d => Sat.pure' (does_mload _ P (Nat.le_refl _) stable ?_ (d.weaken ?_)))
  · rintro s m ⟨hp, len⟩
    obtain ⟨pos, high, _, _, clear⟩ := eval s m hp
    obtain ⟨ptr, _, valid⟩ := src s m hp
    exact ⟨ptr, len, pos, high, valid, clear⟩
  · intro stop g₂ le₂ r
    exact (cont stop g₂ (le.trans le₂) r).mono fun _ _ d =>
      d.weaken fun _ _ done => ⟨done.1.1, done.2⟩
  · intro s m hp
    obtain ⟨_, pos, valid⟩ := src s m hp
    exact ⟨pos, fun cell h => Nat.le_trans ((eval s m hp).2.2.2.2 cell h)
      (header _ _ _ _ valid).1⟩
  · rintro s m ⟨hp, size⟩
    exact ⟨hp, size.trans (header _ _ _ _ (src s m hp).2.2).2⟩

theorem measure_text (fmt : Format) (x : List UInt8) :
    Measures (measure fmt .bytes) (fun M lo heap => Leaves M lo heap .bytes x)
      (fmt.header + chunks x.length) := by
  rw [measure]
  refine measure_buffer (held := fun M lo heap P => Text M lo heap P x)
    (L := x.length) _ (fun _ _ _ _ h => ⟨h.1, h.2.2.2.1⟩) ?_
  intro c post p n at_ P B lo use g pre oom stable _ rn dest eval cont
  refine advance_does oom stable dest (Reads.plus (Reads.ceil rn) _) ?_ cont
  intro s m hp
  obtain ⟨_, len, pos, high, text, _⟩ := eval s m hp
  have top := text.2.1
  have small := text.2.2.1
  have := fmt.small_header
  refine ⟨pos, ?_, by unfold chunks; omega⟩
  rw [eval_plus, ceil32_eval _ _ _ _ len (by omega), ← BitVec.ofNat_add]
  congr 1
  omega

theorem measure_static_array (fixed : a.dynamic = false) (fmt : Format)
    (elem : Measure) (xs : List a.denote) :
    MeasuresBuffer (measureArray fmt a elem) (ArrayAt a xs) xs.length
      (fmt.header + xs.length * a.size) := by
  unfold measureArray
  simp only [fixed, Bool.false_eq_true, ↓reduceIte]
  intro c post p n at_ P B lo use g pre oom stable _ rn dest eval cont
  refine advance_does oom stable dest (Reads.plus (Reads.times rn _) _) ?_ cont
  intro s m hp
  obtain ⟨_, len, pos, high, arr, _⟩ := eval s m hp
  have top := arr.2.1
  have small := arr.2.2.1
  have := fmt.small_header
  rw [Nat.mul_assoc, Nat.mul_comm a.size] at top
  have mul : xs.length * (32 * a.size) = 32 * (xs.length * a.size) := Nat.mul_left_comm _ _ _
  refine ⟨pos, ?_, by omega⟩
  rw [eval_plus, times_bounded_product _ _ _ _ _ len (by omega), ← BitVec.ofNat_add, mul]
  congr 1
  omega

end Omegyu.Compile.Codec
