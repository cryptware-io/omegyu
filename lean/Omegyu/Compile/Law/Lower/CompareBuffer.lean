import Omegyu.Compile.Law.Lower.CompareStep
import Omegyu.Compile.Law.Codec.Lay

/-!
# Comparing two length-prefixed buffers

The length test gates the traversal. An unequal pair never reads an
element, even when the second buffer is shorter. A zero stride needs
only the length test, since every element has the same empty encoding.

On isolated copies of `sameBuffer`, reading both elements from the first
buffer, dropping the previous flag, and omitting the final length check
each broke `sameBuffer_law`. The unchanged copy checked.
-/

namespace Omegyu.Compile.Sim.Comparison

open LowerM
open Codec (Does Stable)

variable {a : Ty} {c : Ir.Context} {lo : Nat} {g : Lowering}
  {pre : Ir.Scope → Ir.Machine → Prop} {xs ys : List a.denote}

theorem empty_stride (zero : a.size = 0) (len : xs.length = ys.length) : xs = ys := by
  have static : a.dynamic = false := by
    cases h : a.dynamic
    · rfl
    have := Codec.Ty.size_pos a h
    omega
  apply List.ext_getElem len
  intro i ix iy
  apply Ty.encode_injective _ (Ty.fits_of_static _ _ static) (Ty.fits_of_static _ _ static)
  rw [List.length_eq_zero_iff.mp ((Ty.length_encode _ _ static).trans zero),
    List.length_eq_zero_iff.mp ((Ty.length_encode _ _ static).trans zero)]

theorem traverse {p q same count : Ir.Expr} {one} (ih : CompareLaw a one)
    (rx ry : Nat) (lengths : rx = ry → xs.length = ys.length)
    (stable : Stable g.nextVar pre) (rp : Reads g.nextVar [p]) (rq : Reads g.nextVar [q])
    (rs : Reads g.nextVar [same]) (clear : ∀ cells, c.cells = some cells → cells.hi ≤ lo)
    (facts : ∀ s m, pre s m → BufferAt lo a xs (p.eval c s.vars) m ∧
      BufferAt lo a ys (q.eval c s.vars) m ∧
      same.eval c s.vars = Ir.ofBool (decide (rx = ry)) ∧
      count.eval c s.vars = BitVec.ofNat 256 xs.length ∧ xs.length < 2 ^ 256) :
    Flag c g pre (fun use =>
      if a.size = 0 then use same
      else
        repeated (.bin .mul same count) [lit 1]
          (fun i state continue_ => do
            let flag ← oneWord "a flag" state
            loadAt (itemAt p i a.size) a.size fun us =>
              loadAt (itemAt q i a.size) a.size fun vs =>
                one us vs fun eq => continue_ [both flag eq])
          fun state => do use (both same (← oneWord "a flag" state)))
      (decide (rx = ry ∧ xs = ys)) := by
  by_cases zero : a.size = 0
  · simp only [zero, ↓reduceIte]
    refine Flag.expr rs fun s m hp => ?_
    rw [(facts s m hp).2.2.1]
    exact congrArg _ (decide_eq_decide.mpr ⟨fun eq => ⟨eq, empty_stride zero (lengths eq)⟩,
      And.left⟩)
  rename_i post
  intro use cont
  simp only [zero, ↓reduceIte]
  let n := if rx = ry then xs.length else 0
  refine Codec.repeated_does _ [lit 1] _ _ g pre n (Inv pre xs ys)
    (fun _ _ _ _ h => by rw [h.2]; rfl) ?_ ?_ ?_
  · intro s m hp
    obtain ⟨_, _, flag, counted, small⟩ := facts s m hp
    refine ⟨?_, ?_, hp, ?_⟩
    · by_cases eq : rx = ry <;> simp [Ir.Expr.eval, Ir.Op2.eval, flag, counted, n, eq, Ir.ofBool]
    · unfold n
      split <;> omega
    · simp [Ir.ofBool]
  · intro g₁ _ fresh
    have bounds : n ≤ xs.length ∧ n ≤ ys.length := by
      unfold n
      split
      · next eq => exact ⟨Nat.le_refl _, Nat.le_of_eq (lengths eq)⟩
      · simp
    have buffers := fun s m (h : pre s m) =>
      And.intro (facts s m h).1 (And.intro (facts s m h).2.1 bounds)
    simp only [List.length_cons, List.length_nil, List.range'_succ, List.range'_zero,
      List.map_cons, List.map_nil]
    refine Sat.bind (oneWord_sat fun e he => ?_)
    cases he
    exact (Sat.forall (ι := Lowering) g₁ fun g' =>
      step ih (Nat.pos_of_ne_zero zero) clear (by rw [fresh]; exact Nat.lt_succ_self _) rp rq buffers
        (post g')).mono fun _ _ each g' _ => each g'
  · intro g₂ le fresh
    simp only [List.length_cons, List.length_nil, List.range'_succ, List.range'_zero,
      List.map_cons, List.map_nil] at fresh ⊢
    refine Sat.bind (oneWord_sat fun e he => ?_)
    cases he
    refine (cont _ g₂ le (Reads.both (rs.mono le.vars) (Reads.var fresh))).mono
      fun _ _ d => d.weaken ?_
    rintro s m ⟨s₀, vals, rfl, hp, rfl⟩
    let w := Ir.ofBool (decide (xs.take n = ys.take n))
    have keep := stable s₀ m (g.nextVar + 1) w (Nat.le_succ _) hp
    refine ⟨keep, ?_⟩
    have flag := (facts _ m keep).2.2.1
    have result : (Ir.Expr.var (g.nextVar + 1)).eval c
        (s₀.vars.set (g.nextVar + 1) w) = Ir.ofBool (decide (xs.take n = ys.take n)) := by
      simp [Ir.Expr.eval, Ir.Vars.set, w]
    rw [show s₀.vars.bind [g.nextVar + 1] [w] = s₀.vars.set (g.nextVar + 1) w from rfl,
      both_eval c _ flag result]
    by_cases eq : rx = ry
    · have ly : ys.take n = ys := by simp [n, eq, lengths eq]
      rw [ly]
      simp [n, eq]
    · simp [eq]

theorem stable_same {n : Nat} {p q : Ir.Expr} (rp : Reads n [p]) (rq : Reads n [q]) :
    Stable n fun s _ => p.eval c s.vars = q.eval c s.vars := by
  intro s m u w le h
  have x := Codec.Stable.eval rp _ s m u w le h
  have y := Codec.Stable.eval rq (q.eval c s.vars) s m u w le rfl
  exact x.trans y.symm

theorem header_eq {x y : U256} {rx ry : Nat} (first : x.toNat = rx) (second : y.toNat = ry) :
    Ir.ofBool (x == y) = Ir.ofBool (decide (rx = ry)) := by
  rw [ofBool_beq, ← first, ← second]
  exact congrArg Ir.ofBool (decide_eq_decide.mpr ⟨congrArg _, BitVec.eq_of_toNat_eq⟩)

/-- The count expression converts a header to the number of loop turns.
For bytes it rounds up to words. For arrays it is the identity. -/
theorem sameBuffer_law {p q : Ir.Expr} {one} (ih : CompareLaw a one)
    (count : Ir.Expr → Ir.Expr) (rx ry : Nat) (lengths : rx = ry → xs.length = ys.length)
    (stable : Stable g.nextVar pre) (rp : Reads g.nextVar [p]) (rq : Reads g.nextVar [q])
    (clear : ∀ cells, c.cells = some cells → cells.hi ≤ lo)
    (facts : ∀ s m, pre s m → BufferAt lo a xs (p.eval c s.vars) m ∧
      BufferAt lo a ys (q.eval c s.vars) m ∧
      (m.memory.loadWord (p.eval c s.vars).toNat).toNat = rx ∧
      (m.memory.loadWord (q.eval c s.vars).toNat).toNat = ry ∧ xs.length < 2 ^ 256 ∧
      ∀ e : Ir.Expr, (e.eval c s.vars).toNat = rx →
        (count e).eval c s.vars = BitVec.ofNat 256 xs.length) :
    Flag c g pre (sameBuffer a.size count one p q) (decide (rx = ry ∧ xs = ys)) := by
  intro post use cont
  unfold sameBuffer
  refine Codec.named_does stable rp fun p' g₁ l₁ r₁ => ?_
  have st₁ := (stable.mono l₁.vars).and (stable_same (c := c) r₁ (rp.mono l₁.vars))
  refine Codec.named_does st₁ (rq.mono l₁.vars) fun q' g₂ l₂ r₂ => ?_
  have le := l₁.trans l₂
  have st₂ := (st₁.mono l₂.vars).and (stable_same (c := c) r₂ (rq.mono le.vars))
  have r₁' := r₁.mono l₂.vars
  refine Sat.bind (Sat.freshVar_le fun g₃ l₃ e₃ => Sat.bind (Sat.freshVar_le fun g₄ l₄ e₄ => ?_))
  have x : Reads g₃.nextVar [.var g₂.nextVar] := Reads.var (by rw [e₃]; omega)
  have y : Reads g₄.nextVar [.var g₃.nextVar] := Reads.var (by rw [e₄]; omega)
  have st₃ := (st₂.mono l₃.vars).and (Codec.stable_loaded (c := c) x (r₁'.mono l₃.vars))
  have st₄ := (st₃.mono l₄.vars).and
    (Codec.stable_loaded (c := c) y (r₂.mono (l₃.trans l₄).vars))
  have rb : Reads g₄.nextVar [.bin .eq (.var g₂.nextVar) (.var g₃.nextVar)] :=
    Reads.bin (x.mono l₄.vars) y
  refine Sat.bind ((Codec.named_does (c := c) (post := post) st₄ rb ?_).mono
    fun code g' d => Sat.pure' ?_)
  · intro same g₅ l₅ rs
    have l := (l₃.trans l₄).trans l₅
    refine traverse (xs := xs) (ys := ys) ih rx ry lengths
      ((st₄.mono l₅.vars).and (stable_same rs (rb.mono l₅.vars)))
      (r₁'.mono l.vars) (r₂.mono l.vars) rs clear ?_ use fun flag g' l' rf => ?_
    · rintro s m ⟨⟨⟨⟨⟨hp, ep⟩, eq⟩, hx⟩, hy⟩, same'⟩
      obtain ⟨bx, bys, lx, ly, small, toCount⟩ := facts s m hp
      rw [ep] at hx
      rw [eq] at hy
      have first := (congrArg BitVec.toNat hx).trans lx
      have second := (congrArg BitVec.toNat hy).trans ly
      refine ⟨ep.symm ▸ bx, eq.symm ▸ bys, ?_, toCount _ first, small⟩
      rw [same']
      exact header_eq first second
    · exact (cont _ _ ((le.trans l).trans l') rf).mono fun _ _ d =>
        d.weaken fun _ _ h => ⟨h.1.1.1.1.1.1, h.2⟩
  · refine Codec.does_mload_at g₂.nextVar (Nat.le_refl _) st₂ r₁' ?_
      (Codec.does_mload_at g₃.nextVar (Nat.le_refl _) st₃ (r₂.mono l₃.vars) ?_ d)
    · rintro s m ⟨⟨hp, ep⟩, _⟩ cells hc
      rw [ep]
      exact Nat.le_trans (clear cells hc) (facts s m hp).1.1
    · rintro s m ⟨⟨⟨hp, _⟩, eq⟩, _⟩ cells hc
      rw [eq]
      exact Nat.le_trans (clear cells hc) (facts s m hp).2.1.1

end Omegyu.Compile.Sim.Comparison
